import Lake
open Lake DSL

/-!
# PropertyKindCalculus — a Lean formalization of Dybkær's ontology on property,
#                 extended with Flater's full tracking of kinds of quantities.

Motivation. Description logic (OWL2/SROIQ) — the substrate of the author's
prior OML metrology vocabularies — faithfully captures the *taxonomy* of
quantities (specialization, instantiation, dimensional factoring) but cannot
express the *calculus*: arithmetic on dimensions, the interaction algebra
between kinds (Flater, NIST TN 1943, App. C), the operator-availability that
Dybkær's scale stratification turns on, or any algebraic *law* as a provable
theorem. PropertyKindCalculus formalizes the ontology in dependent type theory, where
all of that is native.

Sources are vendored under `References/` for clickable markdown links:
  * `References/ontology-on-property.pdf` — Dybkær (2009)
  * `References/NIST.TN.1943.pdf`         — Flater (2016)

## Libraries

  * `PropertyKindCalculus` (default target) — the **exportable core**. Downstream users
    `require` the package and `import PropertyKindCalculus` to get only this. Its
    ontological spine is Mathlib-free, so it builds with just the toolchain:
      - `PropertyKindCalculus.Foundations`     — system / object            (Dybkær Ch. 3)
      - `PropertyKindCalculus.Scale`           — operator-based scale types  (Ch. 12)
      - `PropertyKindCalculus.Kind`            — kind-of-property / -quantity (Ch. 6, 13)
      - `PropertyKindCalculus.Specialization`  — Specializes closure, comparability (OML)

  * `Examples` — worked examples, in a **separate source tree** (`examples/`)
    and namespace `PropertyKindCalculus.Examples`. Kept out of the core so consumers can
    take `PropertyKindCalculus` alone, or additionally `import PropertyKindCalculus.Examples`.

The later `Dimension`/coherence layer (PhysLib `Dimension` as a forgetful
functor) pulls in PhysLib + Mathlib and is added as a further library once the
spine stabilizes. The soil-moisture *retrieval* model is a downstream
application, kept in a separate repository so this package stays focused on
metrology and the ISO/IEC 80000 parts.
-/

/-- Forward this package's `-K cuda` / `-K libtorch` / `-K cuda_home` / `-K libtorch_home` /
`-K torchlean_build_dir` options to the TorchLean dependency (Lake applies command-line `-K`
to the root package only). This package produces libraries and the two parity harnesses — its
`Torch` library elaborates against TorchLean's device buffer externs, never linking them — so
the options matter only where an executable links: a downstream one, or the harnesses, built
with `-K cuda=true` or `-K libtorch=true`, where TorchLean then builds its LibTorch bridge from
the SDK at `libtorch_home` (or `TORCHLEAN_LIBTORCH_HOME`) and the toolkit at `cuda_home`.

The two switches are the vocabulary the downstream packages share. `-K cuda=true` is a CUDA
SDK (and, downstream, that package's own CUDA kernels); `-K libtorch=true` is the bridge
alone, from a CPU-only SDK, on which TorchLean runs the device ops on the host — the way the
harnesses run on a hosted CI runner (`scripts/libtorch-cpu-sdk.sh`). Both reach TorchLean as
its one switch, `cuda=true`; the SDK decides the device. `torchlean_build_dir` names
TorchLean's build tree (its `torchleanBuildDir`): the bridge is one shared library a binary
names by absolute path, so a build that may coexist with another flavour's keeps its own
tree, while a single-flavour build such as CI's passes `.lake/build` and reuses the tree the
libraries were built in. Empty when no option is set, so the default build is unchanged. -/
private def torchLeanOpts : Lean.NameMap String := Id.run do
  let mut m : Lean.NameMap String := Lean.mkNameMap String
  if let some v := get_config? cuda then m := m.insert `cuda v
  if let some v := get_config? libtorch then
    if v == "true" || v == "1" then m := m.insert `cuda "true"
  if let some v := get_config? cuda_home then m := m.insert `cuda_home v
  if let some v := get_config? libtorch_home then m := m.insert `libtorch_home v
  if let some v := get_config? torchlean_build_dir then m := m.insert `torchleanBuildDir v
  return m

package «PropertyKindCalculus» where
  -- The package version — the single source of truth. `scripts/bump-version.sh`
  -- reads and bumps it here, and the blueprint reads this same line at build time
  -- (its `{version}[]` role) so the published document never drifts from the source.
  version := v!"0.119.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩]
  -- **The ratchet**, over every library this package declares. A file added without a
  -- `module` header is reported here rather than discovered by the first consumer that
  -- cannot import it (a `module` file cannot import a non-`module` one). The option warns a
  -- library's IMPORTERS, not its own files, so what it enforces is the boundary, not the
  -- authorship: a plain file *inside* an enforcing library is named the moment anything
  -- imports it. The two libraries that still hold a plain file opt out below, each naming the
  -- measured obstacle; a consumer that knowingly mixes (the blueprint, which cannot follow
  -- while VersoBlueprint is a plain file) says so in its own lakefile.
  requiresModuleSystem := true

-- PhysLib (and, transitively, Mathlib) backs *only* the `Dimension` library
-- below — the dimension/coherence layer that maps each kind to its physical
-- `Dimension`. This package's dimension layer is *parametric in the base-dimension
-- basis*, which requires the parametric `Dimension B` API: the author's own
-- contribution to PhysLib (feature request issue #1441, PR #1447), stacked on the
-- `v4.32.0` toolchain bump (PR #1445). Both are now merged upstream, so we track
-- the upstream `leanprover-community/physlib` `master` branch directly; the exact
-- commit is recorded in `lake-manifest.json`, so the build stays reproducible.
-- NOTE (2026-08-18, v4.33 bump landed upstream): upstream `master` (a7a6d465) did not
-- compile under Lean/Mathlib `v4.33.0` — NNReal mk-coercion proofs in the five `*Unit`
-- modules and the derived `Fintype` on `LTMCTDimensionBase` had rotted. Those repairs
-- were carried on the fork branch `NicolasRouquette/physlib` `lean-4.33` and are now
-- **merged upstream** as PR #1521 (merge commit `a50684a1`, 2026-08-17), so this
-- require is back on `leanprover-community/physlib` `master`. Do not re-pin the fork
-- branch: GitHub deletes a merged PR's head branch, which makes the fork commit
-- unreachable from every remote ref and breaks any *fresh* clone (`fatal: reference is
-- not a tree`) even while a stale local tracking ref still resolves it. A dependency's
-- `lean-toolchain` is informational (the ROOT toolchain builds the closure). Upstream
-- `master` carries the same Mathlib `v4.37.1` pin this package's toolchain expects, so
-- `lake exe cache get` computes matching hashes off the transitive resolution.
require «Physlib» from git
  "https://github.com/leanprover-community/physlib.git" @
  "master"

-- TorchLean (this work's fork, `combined-437` branch) backs *only* the `Torch` library
-- below: the concrete IEEE-754 binary32 carriers (`FP32` rounding spec,
-- `IEEE32Exec` executable) that instantiate the R10 exec/spec refinement bridge.
-- `combined-437` is upstream `lean-dojo/TorchLean` `main` moved to Lean `v4.37.0` / Mathlib `v4.37.0` (
-- the root toolchain builds the closure and cslib's Mathlib pin, required later, wins;
-- the GPU path is LibTorch's ATen, and NVRTC compiles the generated custom operations at run
-- time) with the fork's open upstream PRs merged on top (lean-dojo/TorchLean #43–#47, #50–#54:
-- CPU-only LibTorch host bridge, scalar↔index conversion and nested conditionals in custom
-- computations, device identity, binary64 arithmetic on binary32 buffers, NaN-ignoring
-- `fmin`/`fmax`, linear-time tape recording, power, comparisons, selection and a table lookup on
-- device buffers, the power with a value exponent); this package builds it on its own toolchain. TorchLean brings
-- `FloatLib` transitively, which is where the executable binary32 word
-- (`ExecFloat.Binary 8 23`) and the Flocq rounding theory live. Required after PhysLib so
-- its `doc-gen4 v4.37.0` wins. The core
-- spine never imports it, so `import PropertyKindCalculus` stays Mathlib-free.
require «TorchLean» from git
  "https://github.com/NicolasRouquette/TorchLean.git" @
  "combined-437"
  with torchLeanOpts

-- cslib (the Lean community's computer-science library) backs *only* the `Graph` library's
-- bisimulation module: the labelled transition systems, `IsBisimulation`,
-- `IsWeakBisimulation` and `saturate` the capstone chapter's kind-transporting weak
-- bisimulation is stated with, so the relation between the provenance hypergraph and the
-- computational tape graph is a bisimulation in the textbook sense (Sangiorgi 2011), not
-- a local re-definition. Pinned to cslib's `v4.37.1` tag, whose manifest
-- requires Mathlib `v4.37.1` (the same revision PhysLib resolves to). The core spine never
-- imports it.
require «cslib» from git
  "https://github.com/leanprover/cslib.git" @
  "v4.37.1"

-- SubVerso backs *only* the blueprint's tutorial chapters: they quote regions of the
-- `Examples` library's tutorial exhibits (`-- ANCHOR: name` … `-- ANCHOR_END: name`) live
-- from source, build-verified against it, so the starter file a practitioner copies and the
-- chapter that explains it cannot drift. Requiring it here registers the
-- `+<module>:highlighted` Lake facet those anchors invoke; no module here imports it.
-- Pinned to the tag the blueprint's verso stack resolves (its `lake-manifest.json`) so both sides agree on the highlighting JSON;
-- the two pins move together, as `soil-moisture-model` and `CHDTorch` do for the same facet.
require subverso from git
  "https://github.com/leanprover/subverso" @
  "verso-v4.37.0"

-- NOTE (2026-08-24): there is deliberately **no mathlib require here**, for the same
-- reason there is no doc-gen4 one (below). Mathlib arrives transitively, and the two
-- packages that decide it agree: PhysLib `master` and cslib each require `v4.37.1` (TorchLean
-- `combined-437` asks for `v4.37.0` and is required before cslib), so a root pin would only restate it. The core
-- spine never imports Mathlib, so a plain `import PropertyKindCalculus` stays
-- Mathlib-free either way.
--
-- What this hands to the dependencies is the *choice* of Mathlib version: PhysLib is
-- tracked by branch, so a future move of its pin moves this package's Mathlib with it,
-- and `lake-manifest.json` is where that shows up. Re-pinning at the root is the remedy
-- if they ever disagree — Lake resolves later requires over earlier ones, so such a pin
-- belongs last.

-- NOTE (2026-08-04): there is deliberately **no doc-gen4 require here**. doc-gen4 is pulled
-- transitively (PhysLib and TorchLean each require it; TorchLean's stock `leanprover/doc-gen4` tag
-- wins, being required later — see the ordering discipline above), so it stays in the closure
-- regardless — but this package does not *override* it.
-- As of the pivot in `RENDERING.md` §6 v2 (after doc-gen4 PR #403 was closed on maintainer feedback),
-- `@[pkc_math]` writes its rendered math + source into each declaration's own docstring via core Lean's
-- `Lean.addDocStringCore`, so **no module here imports doc-gen4** — it is only ever resolved, never
-- built by this package. The former `require «doc-gen4» from "../doc-gen4"` dev override (which carried
-- a now-abandoned `DeclMath` hook) has been removed; the API site is produced by the stock transitive
-- doc-gen4 via the ordinary docstring path.
--
-- **(2026-08-04) doc-gen4 is now BUILT here**, by `scripts/build-api-docs.sh` (the `:docs` facets it
-- contributes to the workspace), which publishes the API site under `docs/api/` alongside the Verso
-- blueprint. Still no `require` and still no *import* — the facets come from the transitive package.
--
-- **GOTCHA for anyone adding a library to that docs build:** doc-gen4's `library_facet docs` renders
-- `lib.rootModules`, and Lake defaults `roots := #[<target name>]` — *not* the glob prefix. So a library
-- declared with only `globs := #[.andSubmodules `PropertyKindCalculus.Foo]` has the non-existent root
-- `Foo`, and `lake build Foo:docs` **silently succeeds while generating nothing** ("0 root modules").
-- Every library in the docs build must therefore declare `roots` explicitly, as `Examples` and
-- `DocGenMath` do below.

/-- The exportable core library (Mathlib-free spine). -/
@[default_target]
lean_lib «PropertyKindCalculus» where
  -- The library root `PropertyKindCalculus.lean` plus every submodule under
  -- `PropertyKindCalculus/`. Examples live elsewhere, so they are not swept in here.
  globs := #[.andSubmodules `PropertyKindCalculus]

/-- **The level-literal lint** (`TOOLS.md` §8): a linter that reports a `Quantity` of a level kind
built from a numeral. The libraries of examples and tests load it as a plugin (`plugins :=
#[levelLiteralPlugin]`), so it runs on each of their files whatever the file imports. -/
lean_lib ToolsLevelLiterals where
  srcDir := "tools"
  roots := #[`Tools.LevelLiterals]

/-- The shared library of `Tools.LevelLiterals`, in the form `plugins` takes. A target of the
package, and not the module's facet named in each library's `plugins`: named that way, Lake
built the module once for each library and at the same time, each build writing the same files. -/
target levelLiteralPlugin pkg : Lake.Dynlib := do
  let some mod := pkg.findTargetModule? `Tools.LevelLiterals
    | error "the level-literal lint: module `Tools.LevelLiterals` is not in this package"
  mod.dynlib.fetch

/-- Worked examples — a separate library so the core can be imported alone. -/
lean_lib «Examples» where
  plugins := #[levelLiteralPlugin]
  srcDir := "examples"
  -- `PropertyKindCalculus.Examples.TapeCodegenLutEndToEnd` is a plain file, and the obstacle is
  -- in core rather than here: its `rfl` over
  -- `(("lutfetch:" ++ "demolut").drop "lutfetch:".length).copy` sticks inside
  -- `Array.foldlM.loop` under a `module` header while the same goal reduces in a plain one,
  -- and `import all` of each of the nine core modules that could hold the missing body leaves
  -- it stuck. Everything else in this library is a module.
  allowNonModules := true
  -- `roots` is explicit because the doc build renders `lib.rootModules` (see the NOTE above).
  roots := #[`PropertyKindCalculus.Examples]
  globs := #[.andSubmodules `PropertyKindCalculus.Examples]

/-- **The practitioner tutorial's starter files** (source tree `examples/Tutorial/`, root
namespace `Tutorial`). The blueprint's tutorial part quotes these modules region by region
through SubVerso anchors (`-- ANCHOR: name` … `-- ANCHOR_END: name`), build-verified against
the source, so a chapter cannot drift from the file a reader copies. The root namespace is
deliberately *not* `PropertyKindCalculus`: Lean resolves a module's source through the first
search-path directory that holds the root-namespace folder, and the core library's own
directory comes first, so a module under `examples/PropertyKindCalculus/…` is invisible to
the `+<module>:highlighted` facet (and to source navigation) — a root the core does not use
is the only resolution that works for every library here. `Tutorial.HarmonicOscillatorSquare`
is Mathlib-free; `Tutorial.HarmonicOscillatorRequirements` imports the ForPhysLib case study
and so Mathlib, which keeps this library out of the API docs' Mathlib-free tier. Build with
`lake build Tutorial`. -/
lean_lib «Tutorial» where
  plugins := #[levelLiteralPlugin]
  srcDir := "examples"
  roots := #[`Tutorial]
  globs := #[.andSubmodules `Tutorial]

/-- **The onboarding HCPs' lesson modules.** The blueprint's HCP part quotes them region by
region through SubVerso anchors, build-verified against the source. Build with `lake build HCP`. -/
lean_lib «HCP» where
  roots := #[`HCP]

/-- **The HCP learner worksheets.** Build with `lake build HCPWorksheets`. -/
lean_lib «HCPWorksheets» where
  roots := #[`HCPWorksheets]

/-- **The validation-test suite** (source tree `tests/`, namespace
`PropertyKindCalculus.Tests`). Distinct from the pedagogical `Examples` library: these are
build-time *regression probes* for the two properties a "machine-checked" claim rests on but
that `lake build` does not check on its own —

  * **inhabitation / non-vacuity.** Each verifiable requirement's theorem is applied to a
    *concrete* witness whose hypotheses are discharged by `decide`/`rfl`, so a theorem that
    were vacuously true (an empty universal, an unsatisfiable premise) would fail to compile
    here — the "validate the target is inhabited, not merely well-formed" discipline.
  * **axiom profile.** Each requirement theorem's `#print axioms` is pinned with
    `#guard_msgs`, so a proof silently relocated behind a `sorry` (which emits *no* warning
    on its caller) is caught by the axiom set, not the absence of the `sorry` keyword.

Every probe file is imported by the tier index it belongs to, and the tiers by
`PropertyKindCalculus.Tests` — an *unindexed* probe is never built and guards nothing, so
indexing is part of landing one. Build with `lake build Tests`; CI builds it (and the
Dimension/Uncertainty layers it reaches into) so all sixteen verifiable requirements are
CI-enforced, not just the nine in the core spine. -/
lean_lib «Tests» where
  plugins := #[levelLiteralPlugin]
  srcDir := "tests"
  -- `PropertyKindCalculus.Tests.Torch.Refinement` is a plain file, and the two index modules
  -- that reach it (`…Tests.Torch` and the `…Tests` root) follow it. Its probes read FloatLib's
  -- `ExecFloat` through a facade whose olean this package does not build, so there is nothing
  -- for `import all` to unseal; making them modules means naming and building the leaves of
  -- that call tree first. Everything else in this library is a module.
  allowNonModules := true
  globs := #[.andSubmodules `PropertyKindCalculus.Tests]

/-- The PhysLib-backed coherence layer, in a **separate** source tree
(`dimension/`) so the PhysLib + Mathlib dependency lands here and nowhere else.
Build with `lake build Dimension`. It carries three *library* modules (no example
code — worked examples live in the `DimensionExamples` library below):
  * `PropertyKindCalculus.Dimension`    — `dim` as the forgetful functor into PhysLib's `Dimension`
  * `PropertyKindCalculus.Interaction`  — Flater's interaction algebra (`KMul`/`KDiv`),
    with the dimensional-coherence homomorphism (Flater, NIST TN 1943, App. C).
  * `PropertyKindCalculus.QuantityReal` — the `ℝ` carrier for the representation-parametric
    `Quantity k R` (R10): the proof representation, which needs Mathlib's `ℝ`.
  * `PropertyKindCalculus.LevelReal`    — the `ℝ` charts of a level (`LogCarrier ℝ`) and the law
    of a change of reference (`LevelKind.ofRoot_shift`). -/
lean_lib «Dimension» where
  srcDir := "dimension"
  globs := #[
    .one `PropertyKindCalculus.Dimension,
    .one `PropertyKindCalculus.AngleReform,
    .one `PropertyKindCalculus.IsqBase,
    .one `PropertyKindCalculus.ScaleSpanning,
    .one `PropertyKindCalculus.Interaction,
    .one `PropertyKindCalculus.Function,
    .one `PropertyKindCalculus.DimensionalCoverage,
    .one `PropertyKindCalculus.DimensionalHomogeneity,
    .one `PropertyKindCalculus.KindPrincipleFree,
    .one `PropertyKindCalculus.ExaminationCoverage,
    .one `PropertyKindCalculus.AggregationLaws,
    .one `PropertyKindCalculus.QuantityReal,
    .one `PropertyKindCalculus.LevelReal,
    .one `PropertyKindCalculus.Observable,
    .one `PropertyKindCalculus.FrameReal,
    .one `PropertyKindCalculus.BoundsReal,
    .one `PropertyKindCalculus.CompositeReal,
    .one `PropertyKindCalculus.UnitReal,
    .one `PropertyKindCalculus.UnitConversion]

/-- Worked examples for the Mathlib-backed `Dimension` library — the dimension
functor, the interaction algebra, and the `ℝ` quantity carrier. Kept in the
`examples/` source tree as a **separate library** so that no *library* module
carries `example`/`#eval`/`#guard` code; it pulls in PhysLib + Mathlib
transitively, through the `Dimension`-library modules it imports. Build with
`lake build DimensionExamples`. -/
lean_lib «DimensionExamples» where
  plugins := #[levelLiteralPlugin]
  srcDir := "examples"
  globs := #[.andSubmodules `PropertyKindCalculus.DimensionExamples]

/-- The **standards-grounded** layer: quantity-kinds and units organized to mirror
the ISO/IEC 80000 *Quantities and units* series, citing each part by name and
version only (no normative content is reproduced). PhysLib-backed (its
quantity-kinds carry PhysLib `Dimension`s); the references catalogue alone is
Mathlib-free. Build with `lake build Iso80000`. It carries:
  * `PropertyKindCalculus.Iso80000.References` — the citation catalogue (parts 1–12)
  * `PropertyKindCalculus.Iso80000.Part3`      — a seed of ISO 80000-3 *Space and time* -/
lean_lib «Iso80000» where
  srcDir := "iso80000"
  globs := #[.andSubmodules `PropertyKindCalculus.Iso80000]

/-- The **SysML v2 interchange** layer, in its own source tree (`interchange/`): the neutral
`PkcModel` record with its JSON form, the `MetaM` harvester that reads a PKC model out of
the environment, the emitter that writes it in the PKC DSL (`sysml/PKC.sysml`), the reader
of OpenSysML's API element form, and the emitter of a Lean module the kernel re-checks.
Imports the ISO 80000 catalogue (and so the dimension layer) to harvest the catalogued
kinds, and the core for `Provenance`, `Requirement` and `TapeGraph`. Build with
`lake build Interchange`. -/
lean_lib «Interchange» where
  srcDir := "interchange"
  -- `roots` is explicit because the doc build renders `lib.rootModules` (see the NOTE above).
  roots := #[`PropertyKindCalculus.Interchange]
  globs := #[.andSubmodules `PropertyKindCalculus.Interchange]

/-- The **external cross-reference** layer: typed, decl-indexed annotations that
map this work's declarations to the loci where the corresponding concepts are
defined in Dybkær's *Ontology on Property* (2009) and the VIM 4 2CD (2023-07-31).
The annotations are applied *from afar* (a separate `Annotations` module attaches
the attributes to spine declarations), so the Mathlib-free, meta-free core spine
stays prelude-only. This library imports `Lean` for the attribute/extension
machinery; it does **not** pull in PhysLib or Mathlib. Build with
`lake build CrossRefs`. It carries:
  * `PropertyKindCalculus.CrossRefs.Attributes`  — the `@[dybkaer …]` / `@[vim4 …]`
    parametric attributes, their env extensions, and the harvest API.
  * `PropertyKindCalculus.CrossRefs.Sources`     — the bibliographic identity of the
    two external sources (mirroring `Iso80000.StandardRef`).
  * `PropertyKindCalculus.CrossRefs.Annotations` — the cross-reference annotations,
    promoting the locators already recorded in the spine docstrings to typed data. -/
lean_lib «CrossRefs» where
  srcDir := "crossrefs"
  globs := #[.andSubmodules `PropertyKindCalculus.CrossRefs]

/-- The **requirement-traceability** layer: typed, decl-indexed `@[requirement …]`
annotations mapping each blueprint requirement (R1–R17) to the declarations that
specify, prove, implement, or exemplify it, plus the canonical requirement
catalogue. The blueprint harvests these into a traceability matrix, so it cannot
drift from the source — a renamed declaration is a compile error. The annotations
are applied *from afar*, mirroring `CrossRefs`. The core mechanism
(`Attributes`, `Catalogue`, core-spine `Annotations`) is Mathlib-free; the
`DimensionAnnotations` (R1/R5/R7/R13/R17) and `UncertaintyAnnotations` (R14/R15)
modules reach into the PhysLib/Mathlib-backed layers. Build with
`lake build Requirements`. -/
lean_lib «Requirements» where
  srcDir := "requirements"
  globs := #[.andSubmodules `PropertyKindCalculus.Requirements]

/-- The **application-template** layer: the two templates a document built on this
calculus answers to — the model template (M1–M26) and the deployment template
(D1–D17) — together with the `@[rubric …]` conformance-site attribute and the derived
status a downstream document's conformance matrix is generated from. Generic: the
templates live here, the documents that answer to them live in their own
repositories. Build with `lake build Rubrics`. -/
lean_lib «Rubrics» where
  srcDir := "rubrics"
  globs := #[.andSubmodules `PropertyKindCalculus.Rubrics]

/-- The **terminological dictionary**: one entry per concept the calculus names — the
canonical phrase, its sanctioned short form, a one-sentence gloss, the declarations that
carry it, the blueprint section that defines it, and the retired phrasings that must not
reappear. Read by the blueprint's terminology chapter (the generated dictionary table, which
also checks that every cited declaration exists) and by the `doc-pins` gate, `tools/Tools/DocPins.lean` (the
consistency gate over the blueprint and the root documents, plus a ratchet over the library's
own docstrings). Prelude-only data. Build with `lake build Terminology`. -/
lean_lib «Terminology» where
  srcDir := "terminology"
  globs := #[.andSubmodules `PropertyKindCalculus.Terminology]

/-- The **TorchLean-backed instance** of the R10 exec/spec refinement bridge: the
concrete IEEE-754 binary32 carriers (TorchLean's `FP32` rounding spec and
`IEEE32Exec` executable) realizing `CarrierRefinement` over `ℝ`, and the tape, batch and
device carriers under `Torch/Paradigm`. Every other target that reaches TorchLean builds on
this one. Build with `lake build Torch`. -/
lean_lib «Torch» where
  srcDir := "torch"
  globs := #[.andSubmodules `PropertyKindCalculus.Torch]

/-- **Stage 0 of the uncertainty workstream** (see `UNCERTAINTY.md`): carrier-parametric input
distributions, the inverse-CDF sampler shared by Monte Carlo and systematic propagation, the
Monte Carlo reference propagator, and the linearized GUM/Willink moment-combine methods.
Mathlib- and TorchLean-free — it depends only on the core spine, so it builds with just the
toolchain. Build with `lake build Uncertainty`.

The module list is **explicit** (not `.andSubmodules`) precisely so that the Stage-1 rigor
modules (`.Ladder` over Mathlib's `ℝ`, `.Sensitivity` over TorchLean autograd) can live in the
same `uncertainty/` source tree and namespace **without** being swept into this Mathlib-free
library — they belong to `UncertaintyRigor` below. -/
lean_lib «Uncertainty» where
  srcDir := "uncertainty"
  globs := #[
    .one `PropertyKindCalculus.Uncertainty,
    .one `PropertyKindCalculus.Uncertainty.Carriers,
    .one `PropertyKindCalculus.Uncertainty.Sampling,
    .one `PropertyKindCalculus.Uncertainty.InputDist,
    .one `PropertyKindCalculus.Uncertainty.Budget,
    .one `PropertyKindCalculus.Uncertainty.BoundaryBudget,
    .one `PropertyKindCalculus.Uncertainty.BudgetDag,
    .one `PropertyKindCalculus.Uncertainty.UncertainQuantity,
    .one `PropertyKindCalculus.Uncertainty.Mcm,
    .one `PropertyKindCalculus.Uncertainty.Combine,
    .one `PropertyKindCalculus.Uncertainty.EvidenceKinds,
    .one `PropertyKindCalculus.Uncertainty.Roles,
    .one `PropertyKindCalculus.Uncertainty.Evidence,
    .one `PropertyKindCalculus.Uncertainty.Conformity,
    .one `PropertyKindCalculus.Uncertainty.Ssprc,
    .one `PropertyKindCalculus.Uncertainty.Allocation,
    .one `PropertyKindCalculus.Uncertainty.Adequacy,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.Serialization]

/-- **Stage 1 of the uncertainty workstream** (see `UNCERTAINTY.md` §6): the rigor and
sensitivity layer that the Mathlib- and TorchLean-free Stage-0 `Uncertainty` library above cannot
carry. Two modules, sharing the `uncertainty/` source tree and the `PropertyKindCalculus.Uncertainty`
namespace but built as a separate library so the dependency expansion lands *here* and Stage 0
stays toolchain-only:
  * `PropertyKindCalculus.Uncertainty.Ladder`      — the GUM ⊂ Willink nesting theorems T1
    (cumulant additivity) and T2 (`gum = willink|κ₄=0`), stated and proved over Mathlib's `ℝ`.
  * `PropertyKindCalculus.Uncertainty.ConformityLadder` — why an acceptance limit may tighten
    itself: it rises as `u` falls, never past the tolerance limit, and — the load-bearing one —
    the specific consumer's risk AT that limit does not depend on `u` at all, so a rule built for
    a target risk runs it at every stage of evidence including the first. The fleet's speedup is
    then a corollary of a risk bound rather than a hope.
  * `PropertyKindCalculus.Uncertainty.Sensitivity` — the autograd bridge sourcing the GUM/Willink
    sensitivity coefficients `cᵢ = ∂f/∂Xᵢ` from a WO1 kernel via TorchLean's reverse-mode tape
    (`TapeBuilder`), reusing the model with no rewrite.
Build with `lake build UncertaintyRigor`. Pulls in Mathlib (via `Ladder`) and TorchLean (via
`Sensitivity`). -/
lean_lib «UncertaintyRigor» where
  srcDir := "uncertainty"
  globs := #[
    .one `PropertyKindCalculus.Uncertainty.Ladder,
    .one `PropertyKindCalculus.Uncertainty.ConformityLadder,
    .one `PropertyKindCalculus.Uncertainty.BudgetDagLaws,
    .one `PropertyKindCalculus.Uncertainty.Convolution,
    .one `PropertyKindCalculus.Uncertainty.Coverage,
    .one `PropertyKindCalculus.Uncertainty.QuasiExtensive,
    .one `PropertyKindCalculus.Uncertainty.Sensitivity,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.Grid,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.Absorption,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.Soundness,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.Sterbenz32,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.Fp32Grounding,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.DagBound,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.MeanBound,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.RefinementBridge,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.ExecBridge,
    .one `PropertyKindCalculus.Uncertainty.Adequacy32,
    .one `PropertyKindCalculus.Uncertainty.Adequacy.Significance,
    .one `PropertyKindCalculus.Uncertainty.Experiments.PRSimulation,
    .one `PropertyKindCalculus.Uncertainty.Experiments.EagerProvenance]

/-- **Stage 4 of the uncertainty workstream** (see `UNCERTAINTY.md` §6, "Scale"): the batched
SSPRC/MCM propagators that run the write-once `[NumCarrier α]` kernel at the `CudaT` batch carrier —
all `Nᵢ` samples of an input in one launch, each `NumCarrier` op one LibTorch operation. Its own
library because it depends on the TorchLean `CudaT` carrier, which the
Mathlib/TorchLean-free Stage-0 `Uncertainty` library cannot carry. Note `lake build` only
*typechecks* these modules: `CudaT`'s device ops are `@[extern]` FFI with no interpreter fallback,
and `precompileModules` cannot load the TorchLean graph into the elaborator (it shared-links whole
libraries, and the upstream `ProofWidgets`/`QuantumInfo` `:shared` facets do not build), so a batched
result is *run* — and checked against the scalar reference — only by the `ssprc_batched_parity`
executable below. Build with `lake build UncertaintyBatch`. -/
lean_lib «UncertaintyBatch» where
  srcDir := "uncertainty"
  globs := #[.one `PropertyKindCalculus.Uncertainty.SsprcBatched,
             .one `PropertyKindCalculus.Uncertainty.McmBatched]

/-- **Stage-4 parity harness** (the one executable this package produces). `CudaT`'s device ops are
`@[extern]` FFI with no interpreter fallback, and the TorchLean dependency graph cannot be
`precompileModules`-loaded into the elaborator (upstream `ProofWidgets`/`QuantumInfo` `:shared`
facets do not build), so the batched propagator's numbers cannot be `#guard`ed at build. A compiled
executable links the native `CudaT` code directly, so this harness *runs* `SsprcBatched.run` and
asserts it agrees with the scalar `Ssprc.run`. Run with `lake exe ssprc_batched_parity` from a
build that links TorchLean's LibTorch bridge: `-K libtorch=true` with a CPU-only SDK runs it on
the host (what CI does, through `scripts/libtorch-cpu-sdk.sh`), `-K cuda=true` with a CUDA SDK
and a device runs it on the GPU. The default build links TorchLean's "unavailable" backend, on
which the first device op fails with an explanation, so the default build only links this
harness. Exits `0` on parity, `1` on mismatch. -/
lean_exe «ssprc_batched_parity» where
  srcDir := "apps"
  root := `PropertyKindCalculus.Apps.SsprcBatchedParity

/-- **Stage-4 parity harness for the batched Monte Carlo propagator.** Same arrangement and same
reason as `ssprc_batched_parity` above: `CudaT`'s numbers cannot be `#guard`ed at build, so a
compiled executable links the native code and asserts parity with the scalar `Mcm.run`. Both sides
consume the *same* PRNG draws — `McmBatched.sampleColumns` reproduces the scalar loop's interleaved
order — so the comparison catches a structural bug rather than merely agreeing to within sampling
noise. Run with `lake exe mcm_batched_parity`; exits `0` on parity, `1` on mismatch. -/
lean_exe «mcm_batched_parity» where
  srcDir := "apps"
  root := `PropertyKindCalculus.Apps.McmBatchedParity

/-- **The table-fetch kernel against `LutTable.refFetch`.** A compiled executable evaluates
`LutTable.fetchProgram` on NaN, infinite, out-of-range and interior probes and asserts each value
matches the fp64 reference: in Lean on the CPU always, and as generated CUDA when a CUDA device is
linked. It also runs the emitted C and Julia `tl_lutfetch` helpers when `cc` and `julia` are on the
path. Run with `lake exe lut_cudat_parity`; exits `0` on parity, `1` on mismatch. -/
lean_exe «lut_cudat_parity» where
  srcDir := "apps"
  root := `PropertyKindCalculus.Apps.LutCudaTParity

/-- **The emitted Julia kernel against `evalTape`.** `paradigm.tape_codegen_julia` renders a recorded
tape as a Julia function; the rendering-table theorems cover the alphabet and the demo `#guard`s the
coverage and the ABI, but a `#guard` cannot run Julia. This executable writes the emitted files, runs
`julia` at `Float64` over deterministic pixels and compares every output with `evalTape`: bit-identical
where the cone has no `exp`/`log`, within `--max-ulp` where it does. Exit 2 without a `julia`
(`--allow-missing-julia` makes that a skip). -/
lean_exe «julia_parity» where
  srcDir := "apps"
  root := `PropertyKindCalculus.Apps.JuliaParity

/-- **The documentation-pin gate** (`TOOLS.md` §5 step 1; the tool's header lists its eight checks):
every version, blueprint-status, package-version, requirement-gloss, rubric and terminology claim the
prose makes, read back from the sources and decided — `failures s = [] ↔ Ok s` is the theorem the exit
code rests on. Imports only `Lean`, so CI runs it with `lean --run tools/Tools/DocPins.lean` right after
the toolchain install, before the Mathlib cache; `lake exe doc-pins` is the same program. `--bump` moves
the package version at the sites the gate reads (`pkgSites`, one definition for the bumper and the gate). -/
lean_exe «doc-pins» where
  srcDir := "tools"
  root := `Tools.DocPins

/-- **The HCP ladder's checker** (`TOOLS.md` §5 step 2; the tool's header lists its seven checks):
every chapter's front matter, sections, synopsis vocabulary, anchor references, blueprint excerpts
(`--fix-excerpts`), worksheet and SBVR rendering, decided over one snapshot of the files —
`errors s = [] ↔ Ok s` is the theorem the exit code rests on. `--sbvr SBVR_CHECK` also runs the
pinned `sbvr-check` on the chain and compares each rendering byte for byte (`--fix-sbvr` rewrites
them); its output is data, the verdict is decided here. Imports only `Lean`, so this build compiles two
core-only modules. CI runs `scripts/hcp-check-sbvr.sh`: the same checker built in `tools/sbvr/`, a Lake
package of its own, with SBVR.lean in process (`hcp-check-sbvr`, TOOLS.md §6 Q1). -/
lean_lib ToolsHcpCheck where
  srcDir := "tools"
  roots := #[`Tools.HcpCheck]

lean_exe «hcp-check» where
  srcDir := "tools"
  root := `HcpCheck

/-- **The API-site post-pass** (`TOOLS.md` §5 step 3): splices each per-declaration index block
(`scripts/emit-index-json.lean`) into the doc-gen4 page of the declaration it names, once —
`inject_marked`: a page already carrying the block is left unchanged, so a rerun is safe. A
declaration outside the published Mathlib-free tier has no page and is reported, not an error.
Imports only `Lean`; `scripts/build-api-docs.sh` runs it with `lean --run`. -/
lean_exe «inject-index-docs» where
  srcDir := "tools"
  root := `Tools.InjectIndexDocs

/-- The figure generators' modules (`Tools.Figures.*`), the library behind `blueprint-figures`. -/
lean_lib ToolsFigures where
  srcDir := "tools"
  roots := #[`Tools.Figures]
  globs := #[.submodules `Tools.Figures]

/-- **The blueprint's figures** (`TOOLS.md` §5 step 5): writes `blueprint/figures/*.svg`, or with
`--check` compares them byte for byte with what it would write; `--audience deck --out DIR` the deck's
cake. `blueprint/scripts/make-figures.sh` calls it. -/
lean_exe «blueprint-figures» where
  srcDir := "tools"
  root := `Tools.BlueprintFigures

/-- **The print pass of the PDF** (`TOOLS.md` §5 step 6): the merge, pruning, heading renumbering and
print CSS `html-to-pdf.py` did before WeasyPrint, text to text; `renumberLevels_idem` and
`checkLevels_renumber` its theorems. `blueprint/scripts/render-pdf.sh` runs it, then WeasyPrint. -/
lean_exe «blueprint-print» where
  srcDir := "tools"
  root := `Tools.BlueprintPrint

/-- **The module-system censuses** (`TOOLS.md` §5 step 4): `--tree` counts the files whose first
token outside comments is `module`; `--layers` is the intra-package import graph over every lib at
once (depth, dependents, the migratable frontier, orphans no lib covers — `place_total`); `--closure`
imports the package's sinks in process and reads `ModuleData.isModule` from every olean loaded, the
dependency modules it names blocking every package module above them. `MODULARITY.md`'s numbers. -/
lean_exe «module-census» where
  srcDir := "tools"
  root := `Tools.ModuleCensus
  supportInterpreter := true  -- `--closure` imports the package in process (`importModules`)

/-- **The registry of intended API** (source tree `apiregistry/`; `TOOLS.md` §7): the `#api_surface`
entries, each a declaration nothing reaches yet and the reason it is kept. `unused-audit` reads them
as roots; a registered name that disappears stops this library building. -/
lean_lib «ApiRegistry» where
  srcDir := "apiregistry"
  roots := #[`PropertyKindCalculus.ApiRegistry]

/-- The library of `unused-audit`: the reachability audit and the gate's theorem `drift_clean_iff`. -/
lean_lib ToolsUnusedAudit where
  srcDir := "tools"
  roots := #[`Tools.UnusedAudit]

/-- **The unused-declaration audit** (`TOOLS.md` §7): imports the built package in process and
reports the library declarations no root reaches (theorems, instances, `#api_surface` entries, items
of the four categories, consumers, programs). `--gate` compares with `tools/unused-audit.baseline`. -/
lean_exe «unused-audit» where
  srcDir := "tools"
  root := `UnusedAudit
  supportInterpreter := true  -- imports the package in process (`importModules`)

/-- **The `file://` link pass** (`TOOLS.md` §5 step 5): spells out `index.html` in the directory
links of the blueprint's `html-multi` output so it is navigable over `file://`; `fixHref_idem` and
`rewriteHtml_idem` are the idempotence a rerun relies on, every rewritten target is looked up under
the site root (`--strict` fails on a missing one). `ci-pages.sh` and `blueprint.yml` run it with
`lean --run`. -/
lean_exe «file-links» where
  srcDir := "tools"
  root := `Tools.FileLinks

/-- Worked uncertainty examples grounded in the two source papers (Degenhardt 2025 fictive
example; Willink 2005 gauge-block), in the `examples/` source tree as a **separate library** so
no *library* module carries `#eval`/`#guard`. Build with `lake build UncertaintyExamples`. -/
lean_lib «UncertaintyExamples» where
  plugins := #[levelLiteralPlugin]
  srcDir := "examples"
  globs := #[.andSubmodules `PropertyKindCalculus.UncertaintyExamples]

/-- **Documentation-math rendering** (`docgen/` source tree, namespace
`PropertyKindCalculus.DocGenMath`; see `RENDERING.md`). Renders a `@[pkc_math]`-annotated `Quantity`
definition as human-friendly typeset LaTeX on its doc-gen4 page, via a three-stage presentation
pipeline (lift `Expr → MathTerm`, faithful normalize, precedence pretty-print). It writes the
rendered `$$…$$` equation **and** the definition's Lean source into each decl's own docstring via
core Lean's `Lean.addDocStringCore` (2026-08-04 pivot — `RENDERING.md` §6 v2), so it depends on the
core spine + core `Lean` only, **not** on doc-gen4; the core spine never imports it either. doc-gen4
(and the Lean InfoView) then typeset the docstring math with no special support. The worked example
and its `#guard_msgs` regression pins live in the `Examples` library
(`PropertyKindCalculus.Examples.DocGenMathDemo`), so no module here carries `#eval`/`#guard`.
Build with `lake build DocGenMath`. -/
lean_lib «DocGenMath» where
  srcDir := "docgen"
  -- `roots` is explicit because the doc build renders `lib.rootModules` (see the NOTE above).
  roots := #[`PropertyKindCalculus.DocGenMath]
  globs := #[.andSubmodules `PropertyKindCalculus.DocGenMath]

/-- **The self-index** (source tree `index/`, namespace `PropertyKindCalculus.Index`): the
environment walks that enumerate the library's own annotations, kinds, ontology values, kinded
records and kinded operations as *data* — `IndexTable`s of `IndexCell`s — rather than as the `info`
messages `#kind_edges` and `#kind_boundary_audit` print.

It exists because a *document* needs the rows. The blueprint chapter "Using the library" and the
doc-gen4 index page both render these tables, and both live in Verso-backed packages that the core
must not depend on; so the harvest lives here (plain `Lean` + the core spine + `DocGenMath` for the
rendering attributes) and each document supplies its own ~30-line adapter. That split is also what
lets **downstream** repositories render the same tables: soil-moisture-model requires this package
from git and so can import `PropertyKindCalculus.Index`, but cannot reach `blueprint/`.

`roots` is explicit because the doc build renders `lib.rootModules` (see the NOTE above).
Build with `lake build Index`. -/
lean_lib «Index» where
  srcDir := "index"
  roots := #[`PropertyKindCalculus.Index]
  globs := #[.andSubmodules `PropertyKindCalculus.Index]

/-- **The generated index page** — one module whose *module docstring* is written by
`#pkc_index_page` from the environment, so doc-gen4 renders the whole self-index as that module's
page. Same trick `@[pkc_math]` uses to get typeset equations onto an API page: write markdown into a
docstring and let doc-gen4 do the rest.

A separate library from `Index` because it must **import what it indexes** (the worked examples, the
rendering pipeline), and the harvest has to stay importable by anything without dragging those along.
Build with `lake build IndexPage`; `scripts/build-api-docs.sh` renders it. -/
lean_lib «IndexPage» where
  srcDir := "index"
  roots := #[`PropertyKindCalculus.IndexPage]
  globs := #[.one `PropertyKindCalculus.IndexPage]

/-- **The Mathlib holding pen.** The standing rule has two rungs: generic API goes to PKC
first, and theory generic beyond PKC goes to Mathlib itself. This library is the staging
area for the second rung — directed-graph and quiver theory the incidence-quiver bridge
consumes and Mathlib does not yet have (`Combinatorics/Digraph/` is a two-file stub). Every
declaration lives in the namespace it targets upstream (`Digraph`, `Quiver`, `Relation`),
carries Mathlib-style statements and docstrings, and mentions no PKC vocabulary, so a module
here upstreams by copy, not by translation. Mathlib arrives transitively (PhysLib/TorchLean),
exactly as for `Dimension`; the core spine stays Mathlib-free. Build with
`lake build ForMathlib`. -/
lean_lib «ForMathlib» where
  srcDir := "formathlib"

/-- **The incidence-quiver bridge** — the Mathlib-facing face of the provenance layer.
The core's closures (`reachableFrom`, `influencedFrom`, `ancestorsOf`, `acyclic`) are
prelude-only executables; this library states what they compute — each proved against the
value-flow digraph and the incidence quiver of the same graph, on `ForMathlib`'s
directed-graph theory — so a query's sound direction (absence of a path, finiteness of
paths, acyclicity of a condensation) is a theorem about the number the probe evaluated,
not a reading beside it. Outside the core so `import PropertyKindCalculus` stays
Mathlib-free. Build with `lake build Graph`. -/
lean_lib «Graph» where
  srcDir := "graph"
  roots := #[`PropertyKindCalculus.Graph]

/-- **The PhysLib proposal** (source tree `ForPhysLib/`; see `ForPhysLib/README.md`). The
metrology layer proposed to PhysLib in
[#1579](https://github.com/leanprover-community/physlib/pull/1579), as four prose documents
(`README.md`, `REQUIREMENTS.md`, `MOTIVATION.md`, `PLAN.md`) plus the case studies that supply
their evidence — `ForPhysLib.CaseStudies.HarmonicOscillator`, the oscillator typed four ways
(plain reals, PhysLib `WithDim`, Buckingham-π object tagging, PKC), each run against the whole
MR1–MR19 requirement list (plus the appended MR32) and scored, with every verdict a build artifact (`#check_failure`
probes, `#guard_msgs` pins and theorems, never prose).

Its own library, not a slice of `DimensionExamples`, because the proposal is a **deliverable
with an audience**: it is read as a directory, prose beside the sources that back each claim,
and `lake build ForPhysLib` is the one command that says the claims still hold.

It takes the package directory as its `srcDir` — the same shape as the core
`PropertyKindCalculus` library above — so the tree a PhysLib reader browses is the module path,
with no intermediate mirror of this package's namespace to navigate. That is also why the
directory is `ForPhysLib/CaseStudies/` and not `forphyslib/case-study/`: a module's name is its
directory path, so every component has to be a legal Lean identifier, and the plural leaves
room for the second case study. `PLAN.md`'s `Exhibits/`, `Kinds/`, `Examination/` and
`Metrology/` trees join as siblings under the same root when they land.

`roots` is explicit because the doc build renders `lib.rootModules` (see the NOTE above).
Pulls in PhysLib + Mathlib through the `Dimension` layer it imports. Build with
`lake build ForPhysLib`. -/
lean_lib «ForPhysLib» where
  plugins := #[levelLiteralPlugin]
  roots := #[`ForPhysLib]
  globs := #[.andSubmodules `ForPhysLib]

/-- Preservation and minimum repair for the NAIF Stage 1 contracts.
    Build both proof modules with `lake build NaifQualification`. -/
lean_lib «NaifQualification» where
  srcDir := "qualification"
  roots := #[`naif.Selective, `naif.Revision]
