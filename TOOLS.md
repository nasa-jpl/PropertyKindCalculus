# The tools in Lean: every checker, gate and generator of this package a Lean program, its claims proved

*Status: done. Every tool is a Lean program — §5's seven steps shipped as #85, #87, #92, #93, #97,
#98, #100 and #101; no `.py` file is left in the package, and pixi supplies WeasyPrint alone. §2 is
the record of what each script claimed and what its Lean form proves; §6's questions are closed,
each with its answer.* The rule and its reasons are
engineering-foundation-architecture's `docs/architecture/tools-in-lean.md`, whose first tool
(`hcp-gate`, Lean) this package already runs (`scripts/hcp-assurance.sh`); this note applies the
rule to the tools that live *here*.

This package's gates and generators outside Lean were Python scripts, about 4,500 lines across
twelve files (§2). Each one decides something a reader is then asked to trust: that an HCP
chapter's synopsis names only vocabulary that exists, that the pinned toolchain is the one the
prose claims, that a committed probe is the census's output, that a figure is its generator's.
A Python script carries that decision with nothing but the reader's confidence in its author,
and nothing in `lake build` notices when it is wrong. The rest of this package does not work that
way: a requirement is a theorem or a `#guard`, a census is a command whose output is pinned, a
rendering is a function whose faithfulness is proved. The rule, from here on: **every tool is a
Lean program, and the properties its verdict rests on are theorems.** Python is not a tool
language in this package; shell is glue around `lake`, `git` and `pixi`, nothing more.

Terms, for readers who do not maintain these tools:

- A **gate** is a program CI runs that exits 0 or fails; what it decides is a *claim* the package
  makes (the prose names the pinned version; the HCP chapters are consistent; the figures are
  current).
- A **generator** writes an artifact (a probe file, a figure, an HTML page) from inputs a reader
  can inspect; its claim is that the artifact says what the inputs say — and, when the artifact
  is committed, that regenerating it is a no-op.
- A **property** is a statement about the program a theorem establishes: a predicate is decidable
  and the gate evaluates the decision; a generator is deterministic; a check is complete over a
  closed enumeration rather than a regular expression's reach.
- The **trusted computing base** is what remains unproved: Lean's kernel and compiler, Lake, the
  operating system, and the I/O a tool performs. It is named once (§4) and the same for every tool.

## 1. What a Lean tool buys here, and what it does not

- **Elaboration instead of regular expressions.** Four of the twelve scripts read Lean source
  with regexes — `^module` headers, `#doc (Manual) "…"` titles, `(tags := "…")` lists, `-- example`
  probe lines, `%%% tag := "…" %%%` metadata — and each docstring records a case where the regex
  matched prose it should not have (`module-census.py`: 23 false `module` lines in a package whose
  true count was 0). A Lean tool runs in `lake env` and *asks the environment*: `ModuleData.isModule`
  for adoption, the `Verso` document tree for chapters and their tags, `Lean.Elab.Command` for
  whether a probe elaborates. Nothing is matched; what does not elaborate is an error, not a miss.
- **Closed enumerations instead of counted sentences.** `check-doc-pins.py`'s checks 2, 4, 5 and 6
  each count occurrences of a sentence because "a grep that finds nothing proves nothing". In Lean
  the sites are a `List Site` the bumper and the gate *share* (one definition), the version is read
  from `lean-toolchain` once, and completeness — every requirement glossed, every chapter listed —
  is `∀ r ∈ catalogue, r ∈ glossed`, decided over the catalogue the `Requirements` library already
  exports as data.
- **The census is the generator.** `gen-iso80000-coverage.py` writes a driver, runs `lake env lean`,
  splits its stdout into messages and re-emits them as `#guard_msgs` pins. In Lean the two censuses
  are `CommandElabM` functions the probe already calls; the generator *is* a Lean script calling the
  same functions and printing the probe — no stdout parsing, and determinism (same catalogue, same
  bytes) is a theorem about a pure function of the catalogue, not an observation about a run.
- **Figures as data.** The three SVG generators are deterministic drawings from literal
  coordinates; a Lean emitter over an `Svg` inductive gives the same bytes, and `make-figures.sh
  --check` becomes `decEq` on the committed file.
- **One trusted base.** `IO.FS` for bytes, L4YAML for YAML (the HCP front matter is YAML the script
  parses by hand today, 150 lines of it), `git`, `lake` and `pixi run weasyprint` as subprocesses
  whose exit codes are checked and whose output is data, never a verdict.

It does not buy: correctness of a specification (a wrong required-sections list is wrong in Lean
too), properties of the world outside the process (WeasyPrint's PDF is rendered by WeasyPrint),
or speed (the tools that elaborate pay the imports they elaborate against; CI already pays them).

## 2. The inventory: each Python tool (all gone), what it claimed, the property its Lean form proves

| tool (lines) | claim today | consumers | Lean form | property to prove |
|---|---|---|---|---|
| `HCP/check-hcp.py` (1171): the HCP chapter gate | every `L*.lean` chapter has the `REQUIRED` front-matter fields, its `id` equals its `%%% tag`, the required sections in order; every synopsis bullet names a vocabulary term that is declared (dot-notation members in their namespace); the blueprint's anchor excerpts are byte-equal to the lesson sources (`--fix-excerpts`); every worksheet has its exercises, TODOs, no `#guard_msgs`, and the learning-path lines; `--sbvr`: the ladder's SBVR chain checks clean and `HCP/sbvr/rendered/*.md` is its rendering (`--fix-sbvr`); commented probes are real declarations | CI (`Check HCP blueprint excerpts and the ladder in SBVR`), the chapters' `tools:` lines, `HCP/sbvr/rendered/*.md` headers | `lake exe hcp-check [--sbvr SBVR_CHECK] [--fix-excerpts] [--fix-sbvr]` (`tools/Tools/HcpCheck.lean`, `lean --run` in CI): front matter, synopsis vocabulary, blueprint excerpts, worksheets and commented probes decided over one snapshot of the chapter sources read as text; `--sbvr` runs the pinned `sbvr-check` as a subprocess whose output is data (a private `require SBVR` in this lakefile would break every pull-request build) | `errors_nil_iff`: the exit code is 0 exactly when every check's error list is empty, the `--sbvr` run included; `--fix-excerpts` restores a drifted excerpt byte-identically; a bare `--sbvr` name is left to PATH |
| `scripts/check-doc-pins.py` (750): the pin and status gate | 1 `blueprint/lean-toolchain = lean-toolchain` and every `vX.Y.Z` `inputRev` the pin; 2 each curated site states the version exactly *n* times; 3 every other versioned line classified (EXEMPT) or failed; 4 `blueprint/README.md` lists every chapter, its counts equal the parsed ones, no `_planned_`/🚧/⬜ left; 5 every package-version site declares the same version once, the site list the bumper's; 6 every requirement glossed in the introduction, the count the catalogue's; 7 each application-template chapter glosses every rubric of its template and cites no other; 8 every dictionary term defined once, no retired phrasing where the gate reads | CI (`Check version and blueprint-status claims`, before Elan), `scripts/bump-version.sh` | `lean --run tools/Tools/DocPins.lean` (= `lake exe doc-pins`), core-only, right after the toolchain install and before the Mathlib cache: reads `lean-toolchain`, both manifests, the sites, the chapter sources as text (`chapterTitle` is the first complete `#doc (Manual) "…" =>`), the requirement catalogue; `pkgSites` is the one site list the gate and `--bump V` (`bump-version.sh`) share | the eight checks as decidable predicates over one snapshot, `failures_nil_iff` the exit code's theorem; release tags are exactly `vX.Y.Z`; checks 6 and 7 two-sided (`∀ r ∈ catalogue, r ∈ glossed` and back); check 8 every dictionary term defined once and no retired phrasing where the gate reads |
| `scripts/gen-iso80000-coverage.py` (268): the coverage probe generator | `tests/…/Iso80000/Coverage.lean` is the two censuses' output over every ISO 80000 part, the `_clean` gate pinned exactly where the part's report ends `clean`; `--check` shows the drift's direction | a maintainer after a catalogue change (CI builds `Tests`, where a stale pin fails) | `lake env lean scripts/gen-iso80000-coverage.lean [--check]`: calls `kindExaminationCoverage`/`kindDimensionalCoverage` (the census functions, factored out of the commands) per part and prints the probe; no driver file, no stdout split | `probe catalogue` a pure function (determinism by definition); `cleanGate p ∈ probe ↔ report p ends clean` as a theorem over the emitted list (the "never bless a violation" rule as a property of the emitter) |
| `scripts/import-layers.py` (155), `scripts/module-census.py` (98): the module-system censuses, `MODULARITY.md` | per `lean_lib`, which files are `module`, their depth and dependents, the files no lib covers; the loaded closure's `isModule` per olean | a maintainer migrating bottom-up; `MODULARITY.md`'s numbers | `lake exe module-census [--tree] [--layers [--tsv] [--max-depth]] [--closure [--names]]` (`tools/Tools/ModuleCensus.lean`, the two scripts gone): libs and their globs read from the `lean_lib`/`lean_exe` blocks of `lakefile.lean` (a `Lake.Workspace` cannot be loaded under `lean --run`, which the pre-build instruments need), headers read with comments and literals stripped, closure by importing the sinks in process and reading `ModuleData.isModule` | every tracked `.lean` file attributed to exactly one lib or reported (`partition` total over the file list); `depth` the longest path in the import DAG (a `theorem` over the fold); the comment-aware `module` count equal to the parser's verdict, by construction |
| `scripts/inject-index-docs.py` (133): the API-site post-pass | each per-declaration index block (`emit-index-json.lean`) is spliced into the doc-gen4 page of the declaration it names, once | `scripts/build-api-docs.sh` | `tools/Tools/InjectIndexDocs.lean`, core-only, `lean --run` from `scripts/build-api-docs.sh` (not more of `emit-index-json.lean`: the splice needs only the JSON and the pages); the declaration table and the blocks as hash maps, so the pass is linear in the doc-gen4 database | `Decl.inject_one` and `Decl.inject_idem` over the located declaration: injecting marks it once, a second injection changes nothing; a block whose page is not on the site is counted and skipped — the API site publishes the Mathlib-free tier only, so a kind outside it has no page (never silent) |
| `blueprint/scripts/file-links.py` (86): the `file://` link pass | every Verso directory link in `html-multi` names `index.html`; nothing else changes | `blueprint/scripts/ci-pages.sh` | `tools/Tools/FileLinks.lean`, core-only, `lean --run` from `ci-pages.sh` and `blueprint.yml` (also `lake exe file-links`), defined over `List Char`: the page tokenised into text and `href="…"` pieces, each non-`<base>` value rewritten by `fixChars` (`fixSegs` on the `/`-segments, `#…`/`?…` suffix kept) | `fixHref_idem` for every href value and `rewriteHtml_idem` for the page (via `tokenize_render`: a rewritten page tokenises into the rewritten pieces); every rewritten target looked up at run time under the site root the `<base>` names (`--strict` makes a missing one fatal) |
| `blueprint/scripts/figures/*.py` (1334): the three schematics and the shared icon | `blueprint/figures/*.svg` are what the generators emit (`make-figures.sh --check`) | `make-figures.sh`, `Figures.lean` (`include_str`), the deck's copies (`--out`, `--audience deck`) | `lake exe blueprint-figures [--check] [--out DIR] [--audience deck]` (`tools/Tools/Figures/*.lean`): each figure a pure `String`, the Python's arithmetic in the same order with `Fmt.fmtFixed` (Python's `.Nf` from the exact binary value) — no `Svg` inductive was needed; `make-figures.sh` calls it | `--check` compares bytes (`figureMatches`), `mismatches_nil_iff` its soundness: no mismatch exactly when every committed SVG is its generator's output; `Cake.layersFor_eq` and `baseLayers_audience_free` say where the audience is read |
| `blueprint/scripts/html-to-pdf.py` (478): the PDF | `_out/blueprint/html-single/index.html` merged and paginated into one PDF | `blueprint/scripts/render-pdf.sh` (through `pixi run`) | **stays at the edge**: everything before the render — the merge of the multi-page fallback, the `-verso-*` skipping, heading renumbering and nesting check, bookmark cleanup, the print CSS — moves into a Lean print pass (`blueprint-print`, text → text) that writes the page WeasyPrint is then given by shell; the PDF must not change, so the pass is checked by diffing its HTML against the Python pipeline's on the committed blueprint before the Python goes. The PDF is a rendering, not a claim | the print pass is a pure function of the pages' bytes; its heading renumbering is idempotent (`renumberLevels_idem`) and its output passes the nesting check (`checkLevels_renumber`) — the pass as a whole is not idempotent, by design: it wraps each page in one `<section class="chapter">`, so it is applied once, to Verso's output; WeasyPrint is the trusted base's edge (§4) |
| `scripts/*.sh` (`hcp-check-sbvr.sh`, `hcp-assurance.sh`, `foundation-vocabulary.sh`, `build-api-docs.sh`, `make-figures.sh`, `ci-pages.sh`, `render-pdf.sh`, …) | fetch pinned snapshots, build, run the tools | CI, maintainers | **stay shell**: glue around `git`, `lake` and `pixi` with exit codes checked; no decision is made there (`sbvr-check.sh` went with `tools/sbvr/`, the chain checked in process) | none |

## 3. The package

The tools live in this package, not a sibling: they import what they check.

```
lakefile.lean                     lean_lib ToolsFigures, ToolsUnusedAudit, ApiRegistry; lean_exe doc-pins, hcp-check, module-census,
                                  blueprint-figures, file-links, blueprint-print, unused-audit (srcDir := "tools")
tools/Tools/HcpCheck.lean         §2 row 1 — imports HCP; `--sbvr` runs the pinned sbvr-check as a subprocess
tools/Tools/DocPins.lean          §2 row 2 — core-only, runs before the Mathlib cache
scripts/gen-iso80000-coverage.lean §2 row 3 — a Lean script beside emit-*, roundtrip-*
tools/Tools/ModuleCensus.lean     §2 row 4 — core-only; the lakefile's lib blocks read as text
tools/Tools/InjectIndexDocs.lean  §2 row 5 — core-only
tools/Tools/FileLinks.lean        §2 row 6 — core-only, defined over List Char with its theorems
tools/Tools/Figures/*.lean        §2 row 7 — the generators; tools/Tools/BlueprintFigures.lean their command line
tools/Tools/BlueprintPrint.lean   §2 row 8 — the print pass; WeasyPrint the bounded edge
tools/Tools/UnusedAudit.lean      §7 — the unused-declaration audit; tools/unused-audit.baseline its gate's baseline
apiregistry/                      §7 — the `#api_surface` registry of intended API
```

`lean_exe doc-pins`, `hcp-check`, `module-census`, `blueprint-figures`, `file-links`, `blueprint-print`
with `srcDir := "tools"`, as the parity harnesses already are under `apps/`. Toolchain the package's (`lean-toolchain`); module
system on in every new file (`MODULARITY.md`'s bottom-up rule: the tools import the libraries, so
they come last). CI's steps kept their names; each `python3 …` became `lake exe …`, `lake env lean …` or `lean --run …`.

## 4. The trusted base, named once

- Lean 4 (kernel, compiler), Lake, Verso, doc-gen4, the operating system.
- **Files**: `IO.FS` for bytes; L4YAML for YAML and JSON (`lake-manifest.json`, the index blocks);
  a document that does not parse is an error, never a default.
- **Processes**: `git` (`rev-parse`, `fetch`, `checkout`, `show`), `lake`, and `pixi run` for
  WeasyPrint. Each call's exit code is checked and its output is data, never interpreted as a
  verdict; the verdict is computed in process from what was read.
- **No clock, no randomness, no environment-dependent paths** in anything that produces a committed
  artifact (the probe, the figures, the renderings).

Anything a tool does outside this list is a defect of the tool, not an extension of the base.

## 5. Order of work

1. **`doc-pins`**: the smallest and the one that runs first in CI; it fixes the shared `Verso`
   chapter reader and the shared `sites` definition with the bumper. *Shipped*:
   `tools/Tools/DocPins.lean` (Q3 resolved for it: textual chapter readers, because it runs before
   the blueprint builds).
2. **`hcp-check`**: the largest; `require SBVR` lands here and retires `scripts/sbvr-check.sh`'s
   clone-and-build (the pin becomes Lake's, `lake-manifest.json`, as `hcp-gate`'s already is).
   *Shipped*: `tools/Tools/HcpCheck.lean`; `--sbvr SBVR_CHECK` runs the pinned binary as a
   subprocess whose output is data, and `tools/sbvr/` — a Lake package of its own with
   `require SBVR` (Q1) — builds the same module as `hcp-check-sbvr`, the observations answered in
   process by `SBVR.Record.load`, `ChainFile.run` and `SBVR.Hcp.synopsis` (`renderObs_clean`,
   `checkObs_clean`); `scripts/hcp-check-sbvr.sh` builds and runs it, `scripts/sbvr-check.sh` is gone.
3. **`gen-iso80000-coverage.lean`** and **`inject-index-docs.lean`**: generators that join the Lean
   scripts already in `scripts/`.
   *Shipped (first half)*: `scripts/gen-iso80000-coverage.lean`, `lake env lean --run … [--check]`;
   the censuses called in process (`examinationRows`, `coverageRows`), the probe byte-identical to
   the Python's but for its header; `PartBlock.gate_iff_clean` is the never-bless-a-violation rule.
   *Shipped (second half)*: `tools/Tools/InjectIndexDocs.lean`, a core-only `lean --run` tool rather
   than more of `emit-index-json.lean` (the splice needs no environment, only the JSON and the pages;
   the emitter keeps the environment); `Decl.inject_one` and `Decl.inject_idem` are the one-block
   guarantee over the located declaration.
4. **`module-census`**: the two censuses in one executable; `MODULARITY.md`'s numbers regenerated.
   *Shipped*: `tools/Tools/ModuleCensus.lean` — `--tree`, `--layers [--tsv] [--max-depth]`, `--closure
   [--names]`, output identical to the two scripts' on this tree (`import-layers.py --tsv` row for row;
   the lib names now whole, `doc-pins` not `doc`); `place_total` is the attribution rule for one file,
   `attributeFiles_complete` (every file under a non-root `srcDir` attributed, an orphan, or a reported
   duplicate) and `attributeFiles_unique` (no module name attributed twice) for the walk. One deviation
   from the row: the libs are read from `lakefile.lean` by the same block reader the Python used, not
   from a `Lake.Workspace` loaded in process — `lean --run` has no Lake configuration elaborated, and the
   `--tree`/`--layers` instruments must run on the bare toolchain before anything is built. `MODULARITY.md`
   quotes no census number, so nothing there to regenerate.
5. **`blueprint-figures`** and the **link pass**; `make-figures.sh` and `ci-pages.sh` call them.
   *Shipped (figures)*: `lake exe blueprint-figures [--check] [--out DIR] [--audience deck]`, the
   modules `tools/Tools/Figures/{Fmt,Icon,Lowe,ThreeLayers,Cake}.lean` (`lean_lib ToolsFigures`), each
   figure a pure `String` and `--check` equality on bytes; all three committed SVGs and the deck's cake
   are byte-identical to the Python's. What made that possible: `Fmt.fmtFixed`, Python's `f"{x:.Nf}"`
   (the exact binary value rounded half-to-even, from `Float.toBits`), so no `Svg` inductive was
   needed — the generators are the same arithmetic in the same order. `Cake.layersFor_eq` and
   `baseLayers_audience_free` say where the audience is read (the top layers and the TorchLean chip).
   *Shipped (link pass)*: `tools/Tools/FileLinks.lean`, core-only, `lean --run` from `ci-pages.sh` and
   `blueprint.yml` (pixi is now needed for the PDF alone). The pass is defined over `List Char`: the
   page is tokenised into text and `href="…"` pieces, each non-`<base>` value rewritten by `fixChars`
   (`fixSegs` on the path's `/`-segments, `#…`/`?…` suffix kept). Its theorems are the rerun's:
   `fixHref_idem` for every href value and `rewriteHtml_idem` for the whole page — the latter via
   `tokenize_render`, a rewritten page tokenises into the rewritten pieces, so a second run has
   nothing to do. The run also decides `fixHref (fixHref h) == fixHref h` on every rewritten href,
   and looks every rewritten target up under the output directory against the site root, which each
   page's `<base href>` names, with `.`/`..` resolved as a browser would (`targetFile`; `--strict`
   makes a missing one fatal; off in CI until a full render has shown the count is 0). Byte-identical
   to the Python on a synthetic site covering every rule in its docstring; the one divergence is an
   unterminated `href="` at the end of a page, which the Python closed with a stray quote and this
   pass leaves as text.
6. **`blueprint-print`**: the print pass of `html-to-pdf.py` (merge of the multi-page fallback,
   `-verso-*` skipping, heading renumbering and nesting check, bookmark cleanup, print CSS) as a
   Lean text pass, its HTML diffed against the Python pipeline's on the committed blueprint before
   the Python goes.
   *Shipped*: `lake exe blueprint-print HTML_INPUT OUT_HTML` (`tools/Tools/BlueprintPrint.lean`),
   byte-identical to the Python's merged page on the published blueprint (15.6 MB in, 10.5 MB out,
   0.6 s compiled — hence `lake exe`, not `lean --run`) and on a synthetic multi-page site exercising
   the table-of-contents ordering, every pruning rule and the character references — but for one
   correction the Python lacked: decoded text and attribute values are escaped again on output
   (`escapeText`, `escapeAttr`, `escapeList_no_markup`), so a code span's `&lt;i&gt;` stays text in
   the PDF instead of becoming a tag WeasyPrint swallows; the tokenizer
   reproduces Python's `html.parser` as the pass used it, with CPython's `html5` entity table embedded.
   `render-pdf.sh` runs it and then WeasyPrint's own command line through pixi — no Python file is
   left under `blueprint/`. The synthetic site is committed as `tools/fixtures/blueprint-print/` with
   the page and stderr the Python wrote for it; CI renders it and `cmp`s both, a drift gate that needs
   no WeasyPrint.
7. Delete `scripts/*.py`, `HCP/check-hcp.py`, `blueprint/scripts/**/*.py`; `blueprint/pyproject.toml`
   keeps only WeasyPrint, run as `weasyprint` (its command line), not through a script.
   *Shipped*: each script went with the PR that replaced it, the last (`html-to-pdf.py`) in #101;
   `pyproject.toml` keeps WeasyPrint alone, `render-pdf.sh` runs its command line through pixi. The
   close-out removed the `__pycache__` ignores and the census's skip entry for it, and pointed the
   blueprint's figure docstrings at the Lean generators.

Each step is one PR off `main`, replacing one Python tool and its CI step, byte-identical outputs
where an artifact is committed (the probe, the figures, the renderings, the excerpts) so the switch
is visible as a no-op diff of the artifacts.

## 6. Open questions

1. **Where the SBVR pin lives.** `require SBVR` in this package's lakefile (Lake's pin; Mathlib is
   shared, so the cost is SBVR.lean's own modules) or keep `scripts/sbvr-check.sh`'s clone and call
   the binary. **Default: `require SBVR`**; `HCP/assurance/manifest.yaml`'s `tools.sbvr_lean` stays
   hcp-gate's pin (the record's kernel) and may differ from this package's, as it does today.
   *Resolved:* both, in two packages — `--sbvr` runs the pinned `sbvr-check` as data (#87), inside
   the exit theorem, and `tools/sbvr/lakefile.lean` holds the `require SBVR` pin for `hcp-check-sbvr`,
   the same checker with the library in process. The root lakefile stays without it: a private
   `require` there would break every pull-request build on a runner without credentials; the
   sub-package is built only by `scripts/hcp-check-sbvr.sh`, where they are.
2. **`doc-pins` before the Mathlib cache.** It must run in seconds on a bare checkout. **Default: a
   core-only executable** (`lean_exe doc-pins` whose imports are `Init`, `Lean`, L4YAML), built by
   `lake build doc-pins` before `lake exe cache get`; Elan is installed first, which moves the step
   after Phase 0's toolchain install (about a minute).
   *Resolved:* as the default (#85) — core-only, `lean --run tools/Tools/DocPins.lean` right after
   the toolchain install.
3. **Verso as a dependency of the tools.** Reading chapters and tags through Verso's own document
   tree needs the blueprint package's imports (Verso, the manual genre). **Default: the chapter
   reader is a Lean script in the blueprint package** (`lake env lean`, where Verso is already a
   dependency), emitting the chapter list as JSON that `doc-pins` and `hcp-check` read through
   L4YAML — one reader, two consumers, no Verso in the core.
   *Resolved:* textual readers inside `doc-pins` and `hcp-check` (the chapter sources as text;
   doc-pins runs before the blueprint builds), so no Verso in the core.
4. **WeasyPrint.** Stay (a rendering is not a claim) or replace with a Lean PDF writer. **Default:
   stay**, invoked on the one page `blueprint-print` (step 6) writes; the merge and the print
   preprocessing move into that Lean pass, nothing of them is dropped.
   *Resolved:* stays (#101) — `blueprint-print` writes the one page, `render-pdf.sh` runs
   WeasyPrint's command line on it.
5. **Figures: port or freeze.** The three schematics change rarely; porting 1,334 lines of drawing
   code buys determinism the committed SVGs already exhibit. **Default: port**, because
   `make-figures.sh --check` is a gate and the rule has no exception for rarely-run gates;
   alternative: freeze the SVGs as the source of truth and delete the generators.
   *Resolved:* ported (#100) — all three SVGs and the deck's cake byte-identical, `--check` the gate
   with `mismatches_nil_iff`.
6. **What of the properties is `Decidable` and what is `theorem`.** **Default:** every gate
   predicate is a `def` + `instance : Decidable` + `theorem sound`; no gate evaluates a `Bool`
   function that has no definition it is proved to decide (engineering-foundation-architecture's
   rule, Q6 there).
   *Resolved:* as the default — `failures_nil_iff`, `errors_nil_iff`, `PartBlock.gate_iff_clean`,
   `mismatches_nil_iff`, `Decl.inject_one`, `attributeFiles_complete`/`_unique`,
   `fixHref_idem`/`rewriteHtml_idem`, `renumberLevels_idem`/`checkLevels_renumber` are the gates'
   theorems.
7. **The order.** `doc-pins` first because it is small and CI runs it first; `hcp-check` second
   because it carries the SBVR pin. *Alternative:* `hcp-check` first, since it is the gate the HCP
   chapters cite in their `tools:` lines. **Default: as §5.**
   *Resolved:* as §5.

## 7. The intended API and the unused-declaration audit

**The problem.** A scan that searches the sources for callers reads "no caller" as "dead", and
proposes deleting a conversion to or from a semantic type, an inverse, or the reader of a data
field. Those are not dead code: they are what the type means, and what they lack is their *law*.
Three things replace the search.

**1. State the law.** A round trip, an agreement between two readers, a homomorphism. A theorem is
a kernel-checked user, and the audit takes every theorem as a root.
`PropertyKindCalculus/ApiLaws.lean` holds the first set.

**2. Register the intent.** `#api_surface decl "reason"` (`PropertyKindCalculus/ApiSurface.lean`)
records a declaration that is kept although nothing reaches it, in an environment extension, as
`@[kindPrincipleFree "reason"]` and `@[kindRequirementFree "reason"]` record their exemptions. The
name is resolved when the command elaborates, so a renamed or deleted entry fails the build; the
reason is mandatory and not blank; one declaration has one entry. It is a command and not an
attribute so that the entries sit in one registry library (`apiregistry/`, `lean_lib ApiRegistry`)
and not beside the declaration: an attribute is deleted with its declaration and nothing fails.

**3. Audit by reachability.** `lake exe unused-audit` (`tools/Tools/UnusedAudit.lean`) imports
every built module of the package in process and reports the declarations written in a library
module that no root reaches, in the kernel graph (the constants a type or value mentions) or in the
source graph (Lean's `.ilean` reference index, which also sees `#guard`, `#eval` and `example`).

| Root | Why |
|---|---|
| every theorem | a stated law is a user |
| every instance | instance search reaches it, not a name |
| every `#api_surface` entry | the registry |
| every item of the four categories (the `categoryTypes` list: kinds, attributes, substances, modes) and every declared `Provenance.Contract` | published surface: the indexes harvest the items, the audit commands take the contracts |
| every declaration of `examples/`, `tests/`, `HCP/`, `apps/` and of a program (a module that declares `main`) | consumers: what they use is used |
| every name a top-level command mentions, and every name the blueprint mentions (`blueprint/`'s own `.ilean` files) | `#guard`, `#eval`, a chapter's `{name}` |
| every elaborator, macro, parser, initializer | syntax and start-up reach them |

Not reported: constructors, projections, recursors, compiler-generated auxiliaries, anything of a
dependency. Not seen: a `scripts/*.lean` file (`lean --run`, no build output), so what a script
calls is registered with that reason; and a command that resolves an identifier without recording
a reference (most of the `#kind_*` audit commands), which is why contracts are roots by type.

```
lake exe unused-audit                    # counts, then each finding as path:line: kind name
lake exe unused-audit --gate             # exit 1 unless the findings are exactly the baseline
lake exe unused-audit --write-baseline   # rewrite tools/unused-audit.baseline
```

**The gate.** `--gate` compares the findings with `tools/unused-audit.baseline`, both ways
(`drift_clean_iff`): a new finding fails, and so does a baseline line that is no longer a finding.
The baseline is the list `main` had when the gate was introduced; it is a triage list, not an
approval, and it only shrinks: an entry leaves when its declaration gets a law, an `#api_surface`
entry, a caller, or a decision to delete it. The gate needs every target and the blueprint built,
and fails, as `--write-baseline` does, if a source file or the blueprint has no build output; CI runs it after the blueprint
build. Measured on the full build (508 modules, 7410 audited declarations, private ones included): 4.4 s in the audit,
about 10 s with Lake's start-up.

The gate also fails when two registry modules register one declaration (`#api_surface` refuses
the second entry only where it can see the first), and, given `--base-baseline FILE`, when the
baseline has a line that the target branch's baseline lacks (`grown_nil_iff`); `--write-baseline`
with that option refuses to write such a line. CI passes the
target branch's file on a pull request, so `--write-baseline` cannot admit a new finding: growing
the baseline takes a change to the gate itself, which a reviewer sees.

**The extent pairings.** `--gate` reads a second registry, the one of `extent_pairing`
(`PropertyKindCalculus/ExtentRegistry.lean`), because it is the program that imports the whole
package with its proofs. It fails on a declaration that proves a witness `ExtentKind p e` by another
way than the three allowed (a metaprogram, or a file with `import all PropertyKindCalculus.Extent`,
can build one), and
on a pairing registered in a library module that
`tests/PropertyKindCalculus/Tests/ExtentPairings.lean`, which pins the full list, does not import.

**The numbers on `main` when this was introduced.** 165 findings; 41 gained a law in `ApiLaws.lean`,
8 were registered with a reason (3 more are reached through one of them), 113 are the baseline.

## 8. The level-literal lint

The rule in [`CONTRIBUTING.md`](CONTRIBUTING.md) ("Examples and tests are explicit about every
number") says that a level is built with `LevelKind.ofRoot` from a reference and a quantity of
the root kind. `tools/Tools/LevelLiterals.lean` is the part of that rule a program can decide. It
is a Lean linter, and it reports a level entered as a number:

```lean
example : Quantity dBm.toKind Int := ⟨30⟩
```

```
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind`
from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind
(CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command
with `set_option pkc.levelLiteral.allow "the reason" in`.
```

**What it decides.** A finding is a term written in the source that elaborates to the structure
constructor `Quantity.mk` applied to a numeral, at a kind that unfolds to `LevelKind.toKind _`.
The anonymous constructor `⟨30⟩`, `Quantity.mk 30` and `{ magnitude := 30 }` all elaborate to
that constructor. A numeral is a literal or a closed arithmetic expression of literals (`30`,
`-3`, `1 / 100`, `94.0`); `⟨g⟩` with `g` a variable is not a finding. The linter reads the
elaborated term from the info trees of each command, so the kind is the one Lean inferred: the
second operand of `(⟨80⟩ : Quantity spl.toKind Int) ≤ ⟨85⟩` is reported although no type is
written there, a kind behind a definition is unfolded, and `⟨1⟩ : Quantity power Float` at a
root kind is never reported. A search of the text can do none of the three.

**Gains.** A `Quantity` of a gain kind (`LevelKind.gainKind _`) built from a numeral is a
second class of finding. The rule allows it, because a gain has no reference, so it is off by
default. `set_option linter.pkc.gainLiteral true` reports each as a warning.

**Where it runs.** `lakefile.lean` loads the linter as a plugin (`plugins :=
#[levelLiteralPlugin]`) in the libraries that hold examples and tests: `Examples`, `Tutorial`,
`DimensionExamples`, `UncertaintyExamples` (source tree `examples/`), `Tests` (`tests/`) and
`ForPhysLib`. A plugin runs on every file of a library whatever the file imports, so a new test
cannot miss it, and a finding is an error of `lake build`: the step "Build every declared
target" of CI is the gate. The core library does not load it. The core is where
`LevelKind.ofRoot` applies the constructor, and the examples in its doc comments are text that
Lean does not elaborate.

**Why a linter and not an executable.** An executable over the built environment sees the
constants a file declares, and an `example` or a `#guard` declares none. An executable over the
sources would have to elaborate every file a second time. The linter runs where the term is
elaborated, sees the source position, and reports in the editor as well as in CI.

**Modules awaiting a decision.** Four modules entered levels as numbers before the rule:
`PropertyKindCalculus.Tests.Core.Level`, `ForPhysLib.Electromagnetism.Annex.Levels`,
`ForPhysLib.Exhibits.Electromagnetism.Findings` and `ForPhysLib.Scorecard`. They are listed in
`awaitingDecision`, and there a finding is a warning, printed by every build. Most of them
state exact results at `Int` (`shift`, `sub`, the order), where `LevelKind.ofRoot` is not
available, so what replaces each one is a decision for a maintainer and not a rewrite. A module
leaves the list when its findings are gone. Do not add one: a new file follows the rule.

**The exemption.** One command is exempted with

```lean
set_option pkc.levelLiteral.allow "pins the magnitude `LevelKind.shift` returns" in
example : dBm.shift (relabel 30) cableLoss = ⟨27⟩ := rfl
```

The reason is mandatory: a blank one is an error. The `in` is mandatory too: `set_option
pkc.levelLiteral.allow "…"` on a line of its own, for the commands that follow, is an error, so no
build passes with one. Nothing but the linter's own tests
(`tests/PropertyKindCalculus/Tests/Core/LevelLiteralLint.lean`) uses it.

**What it cannot check.** The linter decides one thing. Review still covers the rest of the
rule:

- that a name says what a quantity is (`metre`, not `x`);
- that a comment or a doc comment states the unit of a magnitude, and states it correctly;
- that a bare number passed to something other than `Quantity.mk` (a function taking a `Float`,
  an upstream definition) is not a quantity without its kind;
- that an expected value on the other side of an equation was derived and not computed by hand;
- that a level entered through a variable (`⟨g⟩`) was built under the rule where `g` came from.
