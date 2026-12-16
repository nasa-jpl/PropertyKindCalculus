import Verso
import VersoManual
import VersoBlueprint
-- Every realized node below is linked to a real declaration via `(lean := "PropertyKindCalculus.…")`
-- and is elaborated for its proved/`sorry` status, so the chapter imports the Stage-0 uncertainty
-- library, the Stage-1 `Ladder` (T1/T2 over `ℝ`) and `Sensitivity` autograd bridge, and the Stage-2
-- `Ssprc` executable pipeline (`Float`) and `Convolution` (T3/T4/T5 over `ℝ`). The `Sensitivity`
-- import pulls TorchLean into the blueprint build, deliberately, so the sensitivity coefficients are
-- a formal lean-linked node rather than prose. The conformity-assessment section links the
-- executable `Conformity` module (reached through the `Uncertainty` umbrella) and the
-- `ConformityLadder` ratchet theorems over `ℝ`. Only the numerical-adequacy capstone remains informal
-- (unbuilt). The chapter cites the two source papers, so it also imports the blueprint's `References`.
import PropertyKindCalculus.Uncertainty
import PropertyKindCalculus.Uncertainty.Ladder
import PropertyKindCalculus.Uncertainty.Convolution
import PropertyKindCalculus.Uncertainty.Coverage
import PropertyKindCalculus.Uncertainty.ConformityLadder
import PropertyKindCalculus.Uncertainty.Sensitivity
import PropertyKindCalculus.Uncertainty.Adequacy.Absorption
import PropertyKindCalculus.Uncertainty.Adequacy.Sterbenz32
import PropertyKindCalculus.Uncertainty.Adequacy.Soundness
import PropertyKindCalculus.Uncertainty.Adequacy.DagBound
import PropertyKindCalculus.Uncertainty.Adequacy.Fp32Grounding
import PropertyKindCalculus.Uncertainty.Adequacy.ExecBridge
import PropertyKindCalculus.Uncertainty.Adequacy.RefinementBridge
import PropertyKindCalculus.Uncertainty.Adequacy.Significance
import PropertyKindCalculus.Uncertainty.Experiments.PRSimulation
import PropertyKindCalculus.Uncertainty.Experiments.EagerProvenance
import PropertyKindCalculus.Uncertainty.BudgetDagLaws
import PropertyKindCalculusBlueprint.References

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Uncertainty quantification and numerical adequacy" =>
%%%
tag := "uncertainty"
%%%

The representation-parametric quantity of R10 carries a model's numbers at whatever carrier a
task needs:

- `ℝ` to prove,
- `Float` to run,
- `FP32` to bound rounding.

This chapter puts
that parametricity to work on two questions a metrology model must answer but the calculus so far
does not:

- _given the uncertainty of the input quantities, what is the uncertainty of the output?_
and
- _does the floating-point representation of the model lose information that matters at the
scale of those uncertainties?_

Both are developed against one shared, additive descriptor placed
on a quantity — never a change to the carrier tower. The design is recorded in full in the
project's `UNCERTAINTY.md`; this chapter is its blueprint face. Stages 0–3 are built and
CI-checked (each item below links to the formal node that realizes it):

- the {bpref "def_uq_inputDist"}[reference layer] and worked examples,
- the {bpref "def_uq_gum"}[GUM] and {bpref "def_uq_willink"}[Willink] combines,
- the autograd {bpref "def_uq_sensitivity"}[sensitivity coefficients],
- the derivative-free {bpref "def_uq_ssprc"}[SSPRC pipeline],
- the five ladder theorems:
  - {bpref "thm_uq_cumulant_additivity"}[T1], cumulant additivity;
  - {bpref "thm_uq_gum_is_willink"}[T2], $`\mathrm{gum} = \mathrm{willink}|_{\kappa_4=0}`;
  - {bpref "thm_uq_ssprc_willink"}[T3], Willink as the projection of the linearized SSPRC;
  - {bpref "thm_uq_affine_reference"}[T4], affine reference equals the mean;
  - {bpref "thm_uq_convolution_cumulants"}[T5], convolution adds cumulants, and
- the numerical-adequacy layer:
  - the executable {bpref "def_uq_adequacy"}[analysis carrier];
  - the per-site theorems:
    - {bpref "thm_uq_absorption"}[A1] absorption,
    - {bpref "thm_uq_sterbenz"}[A2] Sterbenz,
    - {bpref "thm_uq_adequacy_verdict"}[A3] verdict soundness over `ℝ`;
    - the universal capstone {bpref "thm_uq_adequacy_soundness"}[A3′] over an arbitrary model DAG and input box;
    - A2 lifted to the genuine {bpref "thm_uq_sterbenz_fp32"}[binary32 format `fexp32`]; and
  - the {bpref "thm_uq_exec_bridge"}[executable↔spec bridge], certifying the runtime absorption verdict against the `round₃₂` specification
on the computable `IEEE32Exec` word (FloatLib's `ExecFloat.Binary 8 23`), with TorchLean's absorption test
{Manual.citep george_torchlean_formalizing_neural_networks}[]; and
  - the Axis-U {bpref "def_uq_significance"}[significance wiring], coupling the autograd $`c_i` with the descriptor's $`u_i` into the significance scale $`c_i u_i` the
adequacy carrier checks against (Stage 3.4); and
  - its heterogeneous generalization, the {bpref "def_uq_budget_dag"}[kinded `×`/`÷` budget DAG], whose
`ProductKind`/`QuotientKind` edges are threaded through a multi-node graph and whose threaded
propagation {bpref "thm_uq_budget_dag_collapse"}[collapses] to the flat quadrature (residual 2); and
- the conformity-assessment layer (ISO/IEC Guide 98-4): {bpref "def_uq_tolerance"}[tolerance and
  acceptance limits] as bound roles, the {bpref "def_uq_guardBand"}[guard band] derived from a
  {bpref "def_uq_factorForRisk"}[stated risk] or {bpref "def_uq_riskFromCosts"}[from the costs of being
  wrong], a deployed band {bpref "def_uq_bandReading"}[read] as coverage or systematic under
  {bpref "def_uq_classifyBand"}[one classification rule] (with its NaN rule), and the
  {bpref "thm_uq_acceptance_ratchet"}[ratchet theorem] that lets an acceptance limit tighten itself.

Since Stage 3.5 the sensitivity coefficients are also *proved* correct — the reverse pass is the
adjoint of the Fréchet derivative — and Stage 3.6 carries that endpoint from the compiled tape
({bpref "thm_uq_direct_sim"}[direct simulation]) to the tape the bridge actually builds
({bpref "thm_uq_eager_provenance"}[eager provenance]). The kinded `×`/`÷` budget DAG (residual 2) is
{bpref "def_uq_budget_dag"}[realized], its threaded propagation {bpref "thm_uq_budget_dag_collapse"}[proved
to collapse] to the flat quadrature.

# Why formalize this? What the rigor buys

Uncertainty analysis is routinely done in a spreadsheet or a NumPy script, so casting it in a proof
assistant earns its keep only by buying something those tools cannot. It buys five things — each
*exercised by a checked example* below, not asserted here.

- *The published numbers are re-derived under CI, not transcribed.* Each worked example reproduces a
  headline figure of its source paper as a `#guard`, so the `UncertaintyExamples` library *building*
  is what certifies the figure. Degenhardt's fictive model (`UncertaintyExamples.DegenhardtFictive`,
  its {bpref "def_uq_gum"}[GUM] answer cross-checked against a Monte Carlo reference) and Willink's
  gauge block (`UncertaintyExamples.WillinkGaugeBlock`, by {bpref "def_uq_willink"}[the cumulants
  method]) reproduce their papers' $`u_c`, excess $`\gamma_Y`, and expanded-uncertainty half-widths
  to the printed digits.
- *The method hierarchy is a theorem, so the three methods cross-validate for free.* GUM ⊂ Willink ⊂
  SSPRC is a chain of proved homomorphisms ({bpref "thm_uq_gum_is_willink"}[T2],
  {bpref "thm_uq_ssprc_willink"}[T3], resting on {bpref "thm_uq_convolution_cumulants"}[T5]), not a
  slogan. Wherever their hypotheses hold the three answers *must* agree; a discrepancy is a modelling
  error or a broken proof, caught mechanically rather than by eye
  (`UncertaintyExamples.SsprcNesting` pins the shared cumulants $`(41, -1186)`).
- *The sensitivity coefficients are proved equal to the derivative, not merely computed.* The
  $`c_i = \partial f/\partial X_i` the two linearized rungs need come from one reverse pass over the
  write-once model ({bpref "def_uq_sensitivity"}[the sensitivity bridge]); since Stage 3.5 that
  reverse pass is *proved* to be the adjoint of the Fréchet derivative, an endpoint that
  {bpref "thm_uq_eager_provenance"}[holds on the very tape the bridge builds]. A $`c_i` entering a
  budget is therefore correct by theorem, not by trust in an autograd library
  (`UncertaintyExamples.DegenhardtSensitivity` returns $`(5, 5, 2.25)` and reproduces $`u_c = 1.662`).
- *"No information loss" is decided, not hoped for — and at the scale that matters.* The hazard this
  half of the chapter guards is silent: a small-but-significant input uncertainty rounded away in
  floating point, corrupting the result with no error raised. The {bpref "def_uq_adequacy"}[adequacy
  carrier] detects exactly that, and its verdict is {bpref "thm_uq_adequacy_verdict"}[sound and
  complete] — the flag fires *iff* a contribution is genuinely lost — at the half-ulp scale the *same*
  descriptor defines. `UncertaintyExamples.AdequacySwamping` flags a contribution swamped under a
  $`10^8` accumulator and certifies the small-accumulator variant clean, while
  `UncertaintyExamples.AdequacyCoupling` drives {bpref "def_uq_significance"}[the significance
  coupling] — the uncertainty budget and the adequacy check from one descriptor list — so a
  UQ-analysed model is *simultaneously* adequacy-checked at its own uncertainty scale.
- *One model serves proof, differentiation, execution, and certification with no re-implementation.*
  All of the above are interpretations of a single write-once kernel at different carriers, so the
  proved model and the model that runs cannot drift apart — they are one source. The next section
  makes this composition precise; the working consequence is that an edit to the model is proved,
  differentiated, run, and adequacy-checked from the one definition.

None of this substitutes for measurement, or for judgement about which distribution an input follows.
What it removes is a specific class of *silent* errors:
- *a mis-stated propagation law* — the combine rules are *derived*, not asserted: GUM and Willink are
  proved projections of the finer method ({bpref "thm_uq_gum_is_willink"}[T2],
  {bpref "thm_uq_ssprc_willink"}[T3]), so a wrong law surfaces as a broken proof or a numerical
  cross-validation mismatch rather than a plausible-looking answer;
- *a sensitivity taken on trust* — the coefficients $`c_i` are proved equal to the adjoint of the
  Fréchet derivative on the very tape the {bpref "def_uq_sensitivity"}[sensitivity bridge] builds
  ({bpref "thm_uq_eager_provenance"}[eager provenance]), not read off an unverified autograd library;
- *an uncertainty contribution quietly lost to rounding* — the {bpref "def_uq_adequacy"}[adequacy
  carrier] detects {bpref "thm_uq_absorption"}[absorption], and its verdict is
  {bpref "thm_uq_adequacy_verdict"}[sound and complete] at the half-ulp scale the same descriptor
  defines, so a swamped contribution is *reported*, not dropped in silence.

The uncertainty formalism turns each into an
obligation the build must discharge.

# Two orthogonal axes, and why their properties compose

A science model is written *once* as a carrier-polymorphic kernel over `[NumCarrier α]` (the WO1
discipline of the previous chapter). On top of that single source sit _two orthogonal
parametrization axes_:

- *the numeric carrier* $`R` (Axis N) — *how* the numbers are represented: `ℝ` for
  proof, an autograd tape for sensitivity, `FP32`/`RInterval` for numerical adequacy, `CudaT`/
  Tensor for GPU execution, `Float` for a fast CPU reference;
- *the uncertainty descriptor* (Axis U) — *what is known about an input's dispersion*: a
  per-quantity distribution carrying its moments, an inverse cumulative distribution function,
  and a support range.

The value of parametrizing both is that the guarantees *compose* — the same model yields a
proof, a sensitivity, a numerical-adequacy certificate, and a GPU run as different
interpretations, not as four re-implementations:

- *Proof carrier (`ℝ`).* The three uncertainty methods below are one provably nested
  ladder; numerical adequacy is a theorem, not a heuristic.
- *the autograd tape (sensitivity).* Exact sensitivity coefficients $`c_i = \partial f/\partial X_i`
  for the linearized methods, and local surrogates for the sampling method.
- *the uncertainty descriptor (noise).* Measurement uncertainty becomes a first-class,
  composable property of a quantity, in the spirit of the VIM.
- *`FP32`/`RInterval` (no information loss).* A certificate that the model does not silently drop
  a small-but-significant input uncertainty — *at the scale that the same descriptor defines*.
- *`Float`/`CudaT` (fast execution).* The identical model runs, batched, on CPU and GPU.

# The input uncertainty descriptor

:::group "uncertainty"
The uncertainty layer rests on one additive descriptor placed alongside a quantity's magnitude.
It has two faces, matching its two consumers: carrier-parametric *moment data* (what the
linearized methods consume and what the `ℝ`-level theorems are proved about), and a
*sampler* (the inverse-CDF, the single primitive shared by the Monte Carlo and systematic
methods). The support range is carried too, because it is exactly the datum the numerical-adequacy
check needs — the architectural hinge that makes the two halves of this chapter one design.
:::

:::definition "def_uq_momentData" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.MomentData")
The *moment data* of an input: its mean, variance ($`\kappa_2 = u^2`), fourth cumulant
($`\kappa_4 = w`), and third cumulant ($`\kappa_3`, asymmetry). Carrier-parametric — a bare record
over any $`R` — so it exists at `ℝ` for proofs and `Float` for execution alike. The
cumulant constants of the named distributions (normal, uniform, triangular, arc-sine) are the
values tabulated by Willink {Manual.citep willink_evaluation_of_measurement_uncertainty_based_on_moments}[].
:::

:::proof "def_uq_momentData"
Realized. A four-field structure `MomentData R`; the named distributions are *values* built by
smart constructors (`InputDist.normal`, `.uniform`, `.triangular`, `.arcsine`), each filling in
its Willink-Table-1 cumulants — the open-world, values-not-constructors convention the whole
project follows.
:::

:::definition "def_uq_inputDist" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.InputDist")
The *input uncertainty descriptor*: the moment data, an optional rigorous support $`[\mathrm{lo},
\mathrm{hi}]`, and an inverse-CDF sampler. Feeding a random probability to the sampler gives Monte
Carlo; feeding a systematic probability $`(j-\tfrac12)/N` gives the systematic sampling of the
efficient method — one primitive, two methods.
:::

:::proof "def_uq_inputDist"
Realized. `InputDist R` bundles `MomentData` with a `support` and an `invCDF`. The paired
`UncertainQuantity k R` places it alongside a kinded `Quantity k R` as additive metadata, exactly
the pattern R11 used for vector carriers — the carrier tower is untouched.
:::

# The method ladder: GUM ⊂ Willink ⊂ SSPRC

For a model $`Y = f(X_1,\dots,X_k)` with mutually independent, uncertain inputs, three methods
estimate the uncertainty of $`Y`, in increasing fidelity and cost. They are *one* pipeline —
extract each input's contribution, combine the independent contributions, summarize — differing
only in what a contribution is:

- *GUM / law of propagation.* Linearize and combine variances only:
  $$`u_c(Y) = \sqrt{\textstyle\sum_i c_i^2\, u^2(X_i)}, \qquad c_i = \partial f/\partial X_i.`
  A symmetric, Gaussian answer.
- *Willink's cumulants method* {Manual.citep willink_evaluation_of_measurement_uncertainty_based_on_moments}[].
  The same linearization, but combine the _second and fourth_ cumulants,
  $`u_Y^2 = \sum_i c_i^2 u_i^2` and $`w_Y = \sum_i c_i^4 w_i`, form the excess
  $`\gamma_Y = w_Y/u_Y^4`, and read an expanded-uncertainty half-width off the Pearson family via
  the coverage-factor $`k_p(\gamma_Y)`. This recovers the *tail shape* (kurtosis) GUM discards.
- *The SSPRC method* {Manual.citep degenhardt_efficient_alternative_to_monte_carlo}[]. No
  linearization: systematically sample each input, propagate each *separately* through the model,
  reconstruct each input's deviation distribution, and combine them by _convolution_. It
  captures full non-linearity and each input's individual uncertainty contribution, at a fraction
  of the model evaluations a random Monte Carlo needs.

The organizing fact is that these are *provably nested*. All three rest on the additivity of
cumulants under independent summation — Willink's
$`\kappa_r\!\bigl(\sum_j a_j Z_j\bigr) = \sum_j a_j^{\,r}\,\kappa_r(Z_j)`. GUM keeps only
$`\kappa_2`; Willink keeps $`\kappa_2` and $`\kappa_4`; SSPRC's convolution combines *all*
cumulants numerically (Willink himself calls his method "convolution of the components in the
linearized formulation"). So the ladder is a chain of homomorphisms between the methods'
contribution types, and each coarser rung is a *projection* of the finer one — the claim the
ladder theorems below discharge, all five now proved over `ℝ`: T1 and T2 relate GUM and Willink;
T5 shows convolution adds cumulants; T3 uses it to identify Willink with the $`(\kappa_2,\kappa_4)`
truncation of the linearized SSPRC; and T4 pins the SSPRC reference to the mean for an affine model.
The sensitivity coefficients $`c_i` the two linearized rungs need come from the autograd bridge
below, not by hand.

:::definition "def_uq_gum" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.gumStdUnc")
The GUM combined standard uncertainty $`\sqrt{\sum_i c_i^2 u_i^2}`, over a list of sensitivity /
moment-data pairs. The coarsest rung.
:::

:::proof "def_uq_gum"
Realized. `gumStdUnc` folds the $`\kappa_2` contributions. Stage 0 supplied the $`c_i` explicitly;
Stage 1 now sources them from the autograd carrier (one reverse pass over the write-once model at
the input means), leaving this fold unchanged — the Degenhardt example checks the two agree, both
giving $`u_c = 1.662`.
:::

:::definition "def_uq_willink" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.willinkCombine")
Willink's cumulant combine → $`(u_Y, \gamma_Y)`, with the Pearson coverage-factor fits
$`k_{0.95}`, $`k_{0.99}` giving the expanded-uncertainty half-width. The middle rung.
:::

:::proof "def_uq_willink"
Realized. `willinkCombine` combines $`\kappa_2` and $`\kappa_4`; `willinkK95`/`willinkK99` are the
rational Pearson-percentile fits (Willink eqs. 6/7); `willinkHalfWidth99` composes them.
:::

:::definition "def_uq_mcm" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Mcm.run")
The Monte Carlo *reference* propagator: sample the joint input distribution, push each draw
through the model, report the sample mean and standard uncertainty of the output. Makes no
linearization and no combination assumption, so it is the yardstick the cheaper rungs are
validated against.
:::

:::proof "def_uq_mcm"
Realized. `Mcm.run` over the `Float` carrier, drawing each input through its `invCDF`. Efficiency
is not its job — fidelity is.
:::

:::definition "def_uq_sensitivity" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Sensitivity.gradient")
The *sensitivity bridge*: the coefficients $`c_i = \partial f/\partial X_i` that GUM and Willink
need are obtained by instantiating the write-once model at an autograd carrier and running one
reverse pass at the input means — not by hand. This is the `extract` step of the two linearized
rungs, and the narrow, precise role of automatic differentiation here, since the SSPRC method is
derivative-free.
:::

:::proof "def_uq_sensitivity"
Realized (Stage 1, `Sensitivity.gradient`; retargeted in Stage 3.5). The model kernel — the *same*
source run at `Float` for Monte Carlo — is interpreted at TorchLean's reverse-mode `TapeBuilder`
carrier; each input enters as a differentiable leaf, and one *total dense* reverse pass
(`Tape.backwardDenseFrom`, seeded $`1` at the scalar output) reads every $`c_i`, with no model
rewrite. Since Stage 3.5 this is the very entry point TorchLean's soundness theorem
`Tape.Graph.backwardDenseFrom_eq_fderiv` characterizes: on a compiled graph at the `ℝ`
carrier its input-prefix output *is* the adjoint of the Fréchet derivative of the forward
evaluation (the eager-tape provenance — narrowed at Stage 3.6 to a closure-provenance question,
see the direct-simulation theorem below — and the `Float`-vs-`ℝ` deviation remain the two
documented gaps). On the Degenhardt fictive model the bridge returns $`(c_1, c_2, c_3) = (5, 5, 2.25)`
and reproduces the GUM $`u_c = 1.662` exactly (the `DegenhardtSensitivity` example). The op class is
`exp`/`log`/`sqrt` with arithmetic; trigonometric models await tape VJP nodes.
:::

:::theorem "thm_uq_direct_sim" (parent := "uncertainty") (lean := "PRSim.direct_PR_soundness_compiled")
*Direct runtime simulation, closed for compiled tapes (Stage 3.6).* The executable dense reverse
pass on a compiled tape succeeds, and the input-prefix of its gradient *array* — the runtime's own
shape-erased representation, block by block (`ArrCorr`) — realises exactly the adjoint of the
Fréchet derivative of the forward evaluation applied to the seed. Separately, and for *arbitrary*
(not just compiled) value-correct tapes: the reverse pass returns `.ok` provided every backward
closure is *shape-total* — a hypothesis proved for the empty tape, for an appended leaf, and for
any appended node whose contributions go to earlier nodes at their shapes.
:::

:::proof "thm_uq_direct_sim"
Realized (`PRSim.direct_PR_soundness_compiled`, with `backwardDenseFrom_ok` for the totality half
and `forwardSim_toTape` inhabiting the simulation relation; `Experiments/PRSimulation.lean`,
sorry-free). The endpoint is the input-prefix projection of the Stage-3.5 theorem transported to
the runtime array by two erasure lemmas (an erased context realises its own vectorization;
`Array.extract` is the erased typed prefix) — no reverse-pass fold argument is re-derived, so the adjoint mathematics
enters exactly once, through the Stage-3.5 bridge. The totality half threads the "every slot
carries its node's shape" invariant through the accumulation fold, value-free; the shape-totality
hypothesis is honest and necessary, since a value-correct tape with an erroring closure refutes
the unconditioned claim — the closure-provenance identification for the *eager* path is the next
theorem. The `AutogradDirectSim` example instantiates everything concretely and pins the axiom
profiles to the classical trio.
:::

:::theorem "thm_uq_eager_provenance" (parent := "uncertainty") (lean := "PRSim.direct_PR_soundness_eager")
*Eager provenance (Stage 3.6 addendum).* The tape a program actually records — input leaves, then
one `Tape.apply` call per graph node, which is the construction pattern the sensitivity bridge
uses — runs the *same* total dense reverse pass as the compiled tape of the
corresponding graph: same result, same gradient array, from any erased-context seed. Therefore
the Fréchet-adjoint endpoint above holds on the eagerly built tape itself, with no compilation
anywhere in the trusted path.
:::

:::proof "thm_uq_eager_provenance"
Realized (`PRSim.direct_PR_soundness_eager`, via `backwardDenseFrom_eager`;
`Experiments/EagerProvenance.lean`, sorry-free). `EagerBuilds` is the provenance relation: leaves,
then one recorded unary or binary operator per graph node, the node being the operator's own
`LawfulNode.ofArm`. The induction carries one invariant (`TapeInv`): the tape has one live node per
context entry, stores the graph's context, sends contributions only to earlier nodes, and its
dense reverse pass computes the graph's reverse program. `TapeInv.apply` is the step for any
operator of the table with one value output, so no operator is treated separately; it uses the
upstream description of the node `Tape.apply` records. Each recorded operator carries two
hypotheses: no alias rule applies at its parents (`min x x` and `max x x` record one parent), and
its rule emits contributions in port order. Remaining gaps: operators with frozen or detached
ports or several outputs, and the `Float`-vs-`ℝ` deviation — the workstream's own Adequacy claim.
The `AutogradDirectSim` example witnesses `EagerBuilds` for recorded `mul`, `sub` and `exp` tapes,
and `TapeMBridge` for a `do`-block program; both pin the classical-trio axiom profile.
:::

:::theorem "thm_uq_cumulant_additivity" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.willinkCumulants_cons")
*Cumulant additivity (T1).* Combining independent contributions adds their cumulants: the
measurand's combined $`(\kappa_2, \kappa_4)` for an input list is the head input's contribution
plus the combined cumulants of the tail. Equivalently the contribution type is a commutative monoid
under `combine` — *and that it is a monoid is the independence assumption made explicit*. This is
Willink's $`\kappa_r(\sum_j a_j Z_j) = \sum_j a_j^{\,r}\,\kappa_r(Z_j)` for $`r \in \{2, 4\}`, the
fact the whole ladder rests on.
:::

:::proof "thm_uq_cumulant_additivity"
Realized over `ℝ`: `willinkCumulants_cons`, with the `Cumulants` `AddCommMonoid` instance (the
`combine`/`empty` monoid laws) providing the associativity/commutativity/unit that make the
independent fold well-defined.
:::

:::theorem "thm_uq_gum_is_willink" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.gum_eq_willink_of_normal") (tags := "capstone, proved")
*GUM is the $`\kappa_2`-projection of Willink (T2).* The second cumulant of the Willink combine is
exactly the GUM combined variance, so $`\mathrm{gum}` is the cumulant-forgetting coarsening of
$`\mathrm{willink}`. And when every input's fourth cumulant vanishes ($`w_i = 0`, as for normal
inputs) the excess $`\gamma_Y` is zero, the Pearson coverage factor collapses to the standard-normal
percentile ($`k_{0.95}(0) = 1.96`), and the Willink expanded-uncertainty half-width equals GUM's
Gaussian half-width $`1.96\,u_c`. Uses {uses "def_uq_gum"}[the GUM combine] and
{uses "def_uq_willink"}[Willink's combine], resting on {uses "thm_uq_cumulant_additivity"}[cumulant additivity].
:::

:::proof "thm_uq_gum_is_willink"
Realized over `ℝ` (theorem T2 of `UNCERTAINTY.md`, `gum_eq_willink_of_normal`; `#print axioms`
shows it sorry-free — no `sorryAx`). Two parts: `willinkCumulants_kappa2` — the variance fold is
literally the GUM one — and the shape collapse $`w_i = 0 \Rightarrow \gamma_Y = 0 \Rightarrow k_p`
is the standard-normal percentile, so the half-widths coincide. Establishes the top edge of the
ladder; the lower edge — that Willink is the fourth-cumulant truncation of the linearized SSPRC,
because convolution adds cumulants — is theorem T3 below.
:::

# The SSPRC method and the lower ladder rungs

The two linearized rungs replace the model by its gradient at the input means. The *SSPRC method*
{Manual.citep degenhardt_efficient_alternative_to_monte_carlo}[] does no such thing: it keeps the
full model but evaluates it *cheaply* by sampling each input systematically and propagating each
one separately. Its four steps are systematic sampling (each input at the equidistant probabilities
$`P_j = (j-\tfrac12)/N_i` through its inverse CDF), separated propagation (vary one input, hold the
rest at their means, form the deviations $`a_{i,j} = f(\dots,x_{i,j},\dots) - R` from the reference
$`R = f(E(X))`), reconstruction of each input's deviation distribution, and *convolution* of those
distributions into the measurand's. Because the sample counts *add* ($`N_s = \sum_i N_i`) rather
than multiply, it reaches Monte Carlo fidelity at a fraction of the model evaluations — and, keeping
the full model, it recovers the *non-linear* mean the linearized rungs cannot.

:::definition "def_uq_ssprc" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Ssprc.run")
The *SSPRC pipeline*: from the model, the input descriptors, and a per-input sample count, produce the
combined $`(E(Y), u(Y))` by systematic sampling, separated propagation, and convolution — a
derivative-free method whose evaluation budget is additive in the inputs.
:::

:::proof "def_uq_ssprc"
Realized (Stage 2, `Ssprc.run`) over the `Float` carrier. `run` reads $`E(Y) = R + \sum_i E(A_i)` and
$`\mathrm{Var}(Y) = \sum_i \mathrm{Var}(A_i)` off the per-input deviation distributions (means and
variances add under convolution, so the combinatorial convolution need not be materialized);
`runConv` performs the actual discrete convolution and agrees, cross-checking the engine. On the
Degenhardt fictive model with 100 systematic samples per input — 300 evaluations against the Monte
Carlo reference's 20 000 — it returns $`E(Y) = 11.5875` (recovering the non-linear $`+0.3375` offset
that GUM cannot see) and $`u(Y) \approx 1.69`, closer to the Monte Carlo value than GUM's 1.662 (the
`DegenhardtSsprc` example).
:::

:::theorem "thm_uq_convolution_cumulants" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Dist.cumulantsOf_conv")
*Convolution adds cumulants (T5).* For independent centered probability distributions the second and
fourth cumulants are additive under convolution: $`\kappa_r(d_1 \star d_2) = \kappa_r(d_1) +
\kappa_r(d_2)` for $`r \in \{2,4\}`. Equivalently the cumulant map is a homomorphism from the
convolution operation onto the `Cumulants` monoid. This is the mathematical bridge under T3.
:::

:::proof "thm_uq_convolution_cumulants"
Realized over `ℝ` (`Convolution.lean`): convolution is *defined* as the distribution of the sum of
independent contributions — every pairwise sum weighted by the product — and the additivity is
*proved* from the factorization of the joint expectation (`kappa2_conv`, `kappa4_conv`; the
$`-3\,E[X^2]^2` correction is exactly what cancels the cross term $`6\,E[X^2]E[Y^2]` in the fourth
moment of the sum), not assumed. Sorry-free (`#print axioms` → `propext`, `Classical.choice`,
`Quot.sound`).
:::

:::theorem "thm_uq_ssprc_willink" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.cumulantsOf_combinedDeviation") (tags := "capstone, proved")
*Willink is the $`(\kappa_2,\kappa_4)`-projection of the linearized SSPRC (T3).* If each input's
deviation distribution is a centered probability distribution realizing its declared moments, then
the cumulants of the convolved combined deviation are *exactly* the Willink combined cumulants
$`(\sum_i c_i^2 u_i^2,\ \sum_i c_i^4 w_i)`. So convolving the separately-propagated inputs and
truncating at the fourth cumulant reproduces $`\mathrm{willink}` — the lower edge of the ladder,
whose upper edge is {uses "thm_uq_gum_is_willink"}[T2]. Rests on
{uses "thm_uq_convolution_cumulants"}[convolution adding cumulants].
:::

:::proof "thm_uq_ssprc_willink"
Realized over `ℝ` (`cumulantsOf_combinedDeviation`): induction over the input list, each step the
scaling law $`\kappa_r(c_i \cdot Z_i) = c_i^{\,r}\,\kappa_r(Z_i)` followed by the convolution
homomorphism T5, landing on `willinkCumulants` term by term. Together with T2 this closes the ladder
$`\mathrm{GUM} \subset \mathrm{Willink} \subset \mathrm{SSPRC}` as a chain of homomorphisms
(the `SsprcNesting` example applies it to concrete distributions, pinning $`(\kappa_2,\kappa_4) =
(41, -1186)`). Sorry-free.
:::

:::theorem "thm_uq_affine_reference" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.combinedDeviation_isCentered")
*The SSPRC reference equals the mean for an affine model (T4).* When every input's deviation
distribution is centered — the case of a linear/affine model — the combined deviation is centered, so
the reference value $`R = f(E(X))` equals $`E(Y)`. The non-linearity signature $`E(Y) - R` is exactly
the non-vanishing of $`\sum_i c_i\,E(Z_i)` when a deviation distribution is *not* centered — the gap
the Degenhardt fictive example exhibits (0.3375) and the linearized rungs structurally miss.
:::

:::proof "thm_uq_affine_reference"
Realized over `ℝ` (`combinedDeviation_isCentered`, with `mean_combinedDeviation` giving the general
gap $`\sum_i c_i\,E(Z_i)`): the mean of a convolution is the sum of the means (weighted by the unit
totals), so a fold of centered contributions is centered. Sorry-free.
:::

# Numerical adequacy of the floating-point representation

A floating-point representation is *numerically adequate* for a model, given the input ranges and
uncertainties, exactly when evaluating it loses no information significant *at the scale of those
uncertainties*. The qualifier is what makes the notion checkable, and it is why this half of the
chapter shares Axis U's descriptor: the yardstick is the very $`c_i\,u_i` and support the
uncertainty methods already carry. The textbook failure — adding a small floating-point number to
a large one and losing the small one — becomes precise: an input whose uncertainty contribution
$`c_i\,u_i` falls below half a unit in the last place of the accumulated sum is *numerically
invisible*, a silent corruption of the uncertainty result. Its exact-cancellation dual (a
difference of near-equal quantities is exact by Sterbenz, yet amplifies *relative* uncertainty)
is the same two views — floating-point and uncertainty — meeting again.

The idiomatic realization is *numerical adequacy as a carrier*: because the model is WO1 over
`[NumCarrier α]`, instantiating it at an analysis carrier that tracks each value's magnitude and
carried uncertainty, and checks each operation for swamping and cancellation, yields the adequacy
report *for free* — no model rewrite. The check is sound because the swamping threshold is exactly
half a unit in the last place, a fact proved on the rounding grid over `ℝ` and grounded in
TorchLean's binary32 `FP32` unit-in-the-last-place lemmas (`Adequacy.Fp32Grounding`, which imports
the genuine — `noncomputable` — Flocq port); the executable carrier computes the same threshold over
`Float`.

:::definition "def_uq_adequacy" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy")
The *adequacy analysis carrier*: a value carrying its magnitude, its propagated uncertainty, and an
accumulated report of adequacy violations. As a `NumCarrier`, any write-once model instantiates at it
and is analyzed for floating-point information loss with no rewrite — the *runtime certificate*, the
pragmatic first target of the numerical-adequacy layer.
:::

:::proof "def_uq_adequacy"
Realized (Stage 3, `Adequacy`) over the `Float` carrier. Addition runs a swamping check (the
smaller-magnitude operand's uncertainty against half the sum's ulp), subtraction a cancellation check
(relative uncertainty reaching 100%); the `NumCarrier` instance closes with these plus the arithmetic
and `MathCarrier` fields, so the *same* kernel the earlier rungs evaluate runs here to emit the
report. The `AdequacySwamping` example flags a large-accumulator model and certifies its
small-accumulator variant clean — one WO1 kernel, checked for free.
:::

:::theorem "thm_uq_absorption" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy.absorb")
*Absorption (A1).* On the rounding grid of spacing `u` (a ulp), a representable value perturbed by
strictly less than half a ulp rounds back unchanged: $`|y| < u/2 \Rightarrow
\mathrm{round}_u(x + y) = x`. The perturbation carries *no* information into the result — floating-point
swamping made precise — and its converse (`resolve`) shows a perturbation of at least half a ulp does
move the result, so half a ulp is the *exact* absorption threshold.
:::

:::proof "thm_uq_absorption"
Realized over `ℝ` (`Adequacy.Absorption.absorb`, with `resolve` the converse): on the uniform grid
`u·ℤ`, `round_u(x+y) = u·round((x+y)/u)`, and `|y| < u/2` places `(x+y)/u` within a half-integer of
`x/u`, so it rounds to `x/u`. The binary32 realization is TorchLean's `neuralRound` nearest-point
optimality and `neuralUlp` (`Adequacy.Fp32Grounding`). Sorry-free.
:::

:::theorem "thm_uq_sterbenz" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy.flx_sterbenz")
*Sterbenz (A2).* The difference of two positive floating-point numbers representable at precision
`p` that lie within a factor of two of each other ($`y \le x \le 2y`) is *itself* representable at
precision `p` — so near-equal subtraction is *exact*, introducing no rounding error. Its dual is the
uncertainty hazard: that exact difference can have *relative* uncertainty ≥ 100% (`relUnc_amplifies`).
:::

:::proof "thm_uq_sterbenz"
Realized over `ℝ` (`Adequacy.Sterbenz32.flx_sterbenz`), the real-number analogue of FloatLib's
`genericRepresentable_flx_sterbenz`: align both operands to the smaller exponent, and the factor-of-two
condition bounds the difference's mantissa below `2^p`. `sub_exact_on_grid` gives the grid form (the
difference rounds to itself). Sorry-free. Stage 3.2 carries this to the FLT/`fexp32` format binary32
actually uses (gradual underflow) — the genuine grounding is `thm_uq_sterbenz_fp32`.
:::

:::theorem "thm_uq_sterbenz_fp32" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy.round32_sterbenz_exact") (tags := "capstone, proved")
*Sterbenz at the binary32 format (A2, Stage 3.2).* The same exactness at the format binary32 *actually
uses* — `fexp32 = \mathrm{FLTExp}\,(-149)\,24` (FloatLib's `Model.fexpOf` at binary32), an `FLT` format with gradual underflow: for
representable binary32 `u`, `v` within a factor of two ($`u \le 2v`, $`v \le 2u`), the exact difference
is already on the grid, so $`\mathrm{round}_{32}(u - v) = u - v`. This realizes the `FLX`-model
{uses "thm_uq_sterbenz"}[A2] at the real gradual-underflow format, and its `FP32`-typed corollary
`sub32_exact_of_sterbenz` makes a near-equal binary32 subtraction *lossless*.
:::

:::proof "thm_uq_sterbenz_fp32"
Realized over `ℝ`/`FP32` (Stage 3.2, `Adequacy.Fp32Grounding.round32_sterbenz_exact` /
`sub32_exact_of_sterbenz`), grounded in FloatLib's `Model.roundAt_sub_eq_of_sterbenz`, over its `genericRepresentable_flt_sterbenz`. That
`FLT` Sterbenz lemma splits on the underflow boundary `β^(prec+emin)`: on the subnormal side the fixed
`emin` grid subtracts exactly (`flt_to_fix` → `fix_sub` → `fix_to_flt_of_abs_le`), on the normal side it
transports through the unbounded `FLX` family (`flt_to_flx` → `flx_sub_of_le_two_mul` → `flx_to_flt_of_normal`; each step is a FloatLib lemma named `genericRepresentable_…`).
Composing it with `round_preserves_generic` (rounding is the identity on representable reals)
gives $`\mathrm{round}_{32}(u - v) = u - v`, so the per-op `sub32_within_half_ulp` half-ulp bound
collapses to *zero* in the Sterbenz regime. Sorry-free (`[propext, Classical.choice, Quot.sound]`),
exercised by the `AdequacySterbenz32` example.
:::

:::theorem "thm_uq_adequacy_verdict" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy.verdict_sound") (tags := "capstone, proved")
*Adequacy verdict soundness (A3).* At an addition site, the carrier's flag — the operand's
uncertainty is below half the accumulator's ulp — holds *if and only if* the contribution is
genuinely lost (the rounded sum is unchanged by that uncertainty). So the flag is *sound* (flag ⟹
lost) and *complete* (lost ⟹ flag): the theorem that makes the carrier's report trustworthy. Rests
on {uses "thm_uq_absorption"}[absorption and its converse].
:::

:::proof "thm_uq_adequacy_verdict"
Realized over `ℝ` (`Adequacy.Soundness.verdict_sound`): the forward direction is A1 `absorb`, the
reverse is the contrapositive of `resolve`, giving the biconditional `unc < ½ ulp ↔ fl(s + unc) = s`
for a representable accumulator and an uncertainty within one ulp. The `AdequacyLadder` example applies
it to concrete values with a sorry-free axiom profile. This is the per-site soundness that grounds the
runtime carrier.
:::

:::theorem "thm_uq_adequacy_soundness" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy.dag_fp32_box_faithful") (tags := "capstone, proved")
*Universal adequacy soundness (A3′, the capstone).* Abstract a write-once model as a binary32
evaluation DAG over the full operator class `+`/`−`/`×`/`÷`. For *any* two inputs — in particular
every input in a box around a nominal one — the `FP32`-computed measurand's *variation* reproduces the
exact `ℝ`-computed variation up to a proven, DAG-additive rounding budget; and when no site rounds
anywhere (flag-free — no absorption at any addition, every subtraction in the Sterbenz
{uses "thm_uq_sterbenz"}[A2] regime), the bound collapses to *equality*. This lifts the per-site
verdict {uses "thm_uq_adequacy_verdict"}[A3] across a whole evaluation, and is the theorem that binds
the layer to R10's exec/spec refinement.
:::

:::proof "thm_uq_adequacy_soundness"
Realized over `ℝ`/`FP32` (Stage 3.1, `Adequacy.DagBound`). The forward-error accumulation
`dag_fp32_error_bound` composes the per-operation half-ulp bounds
(`Adequacy.Fp32Grounding.{add32,sub32,mul32,div32}_within_half_ulp`, the genuine
`FP32.{add,sub,mul,div}_abs_error`) with the triangle inequality *and* the first-order propagation of
operand errors along the DAG; applying it at both inputs and one more triangle step gives the
box-faithfulness bound `dag_fp32_box_faithful`, and `dag_fp32_box_exact_of_flagFree` is the flag-free
equality. The *linear* nodes `+`/`−` pass operand error through with coefficient one; the *nonlinear*
`×`/`÷` carry the GUM magnitude factors (`|b|`, `1/|b|`, `|a|/|b|²`), a `div` node's bound holding on
the nonzero-denominator side condition `Regular` (vacuous on `÷`-free DAGs). Sorry-free (`#print
axioms` → `[propext, Classical.choice, Quot.sound]`), instantiated on concrete `+`/`−`/`×`/`÷` DAGs in
the `AdequacyDag` example (the executable-carrier bridge {uses "thm_uq_exec_bridge"}[is built, Stage
3.3]).
:::

:::theorem "thm_uq_flagfree_relocated" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy.flagFree_iff_exactRepresentable") (tags := "proved")
*Flag-freedom is a condition on the exact evaluation.* The flag-free hypothesis of A3′ is phrased
about the floating-point intermediates, so settling it means evaluating in binary32 first. Asking
instead that every node's *exact* value be a binary32 number is a question about the `ℝ` model and
its inputs — and it cuts out the same inputs.
:::

:::proof "thm_uq_flagfree_relocated"
Realized as `ExactRepresentable` and `flagFree_iff_exactRepresentable` (Stage 3.8,
`Adequacy.DagBound`). Both directions of the induction need the operand condition first, which is
what identifies the two readings of a node's operands; the node step is then
`Fp32Grounding.round32_eq_self_iff`, that `round32` fixes exactly the representable reals. That
characterization is also what makes the relocated condition *minimal* for this conclusion: nothing
weaker on a node's exact value keeps that node from rounding.

The consequence worth stating is that the flag-free theorems are now about an inhabited regime.
`AdequacyDag` discharges `ExactRepresentable` on a doubling chain at two input assignments and
derives the box equality with no hypothesis left standing — where `mix_box_exact` and
`prod_box_exact` assume flag-freedom and nothing supplies it.

What is *not* done is the weaker regime the residual list still carries: a no-absorption condition
would *allow* rounding and ask only that a tracked contribution survive it, which makes equality of
the variations false and so requires a different conclusion — a resolution statement lifting A1's
converse `resolve` along the DAG, as `dag_fp32_error_bound` lifts the half-ulp bound.
:::

:::theorem "thm_uq_which_bridge" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy.refinementFixes_iff_exactRepresentable") (tags := "proved") (effort := "small")
*Which bridge carries which half.* Two routes connect the executable rung to the specification: the
{uses "def_carrier_refinement"}[algebraic one], whose content is one equation per operator, and the
per-operation error bounds, whose content is one bound per operator. They are not alternatives. The
forward-error accumulation is metric and rests on the bounds; the exactness regime is algebraic and
is a statement about the refinement's rounding — which this theorem proves by showing the two
vocabularies pick out the same evaluations.
:::

:::proof "thm_uq_which_bridge"
Realized in `Adequacy.RefinementBridge`. The identification is definitional — the refinement rounds
by the format's own rounding — so the induction does nothing but apply, at each node, that rounding
fixes exactly the representable reals.

The reason to keep both routes rather than consolidate is that their side conditions are about
different things. The division law is unconditional at the specification rung only because $`\mathbb{R}`
totalizes division by zero, which is why the executable rung instead carries the divisor's nonzero
decoded mantissa — a question of *definedness*. The adequacy DAG's regularity condition is unrelated
to that: the per-operation bound for division has no hypothesis at all, and regularity guards the
*propagation* factors — a question of *magnitude*. Merging them would conflate the two, and the
{uses "thm_licenses_agree_nonneg"}[weighted mean] is where that would cost something: at its single
division node the two rungs' licenses are independent in both directions.
:::

:::theorem "thm_uq_exec_bridge" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy.exec_verdict_sound") (tags := "capstone, proved")
*Executable↔spec bridge (Stage 3.3).* The verdicts above are stated over the `noncomputable` `ℝ`/`FP32`
specification, but the *runtime* carrier must compute a verdict. Lean's host `Float` is binary64 (and,
on the pinned toolchain, a structure over core's `Float.Model` — `examples.tape_host_float_model`),
not the float32 this verdict is about, so the certified check is *stated* on the
*computable* `IEEE32Exec` word, FloatLib's `ExecFloat.Binary 8 23` (and the runtime `Float32` carrier is then proved to compute exactly
this verdict — the next node). There the ULP is genuinely computed from a bit pattern (`ulpExp?`, matching
the spec `ulp₃₂` whenever it answers — `none` on NaNs and infinities), and the kernel's absorption test `isAddAbsorbed s δ` — the float32 sum is unchanged —
*certifies* the specification: the exact real sum rounds back under $`\mathrm{round}_{32}`. So the
computed adequacy verdict is provably the specified {uses "thm_uq_adequacy_verdict"}[A3] one, on the
finite fragment. The residual `Float32 ↔ IEEE32Exec` step is a FloatLib theorem over Lean's logical
model of `Float32`, for finite operands; what stays trusted is that the compiled runtime primitives
agree with that logical model — the irreducible hardware trust boundary.
:::

:::proof "thm_uq_exec_bridge"
Realized over `ℝ`/`IEEE32Exec` (Stage 3.3, `Adequacy.ExecBridge`). `exec_verdict_sound` is TorchLean's
`roundAt_add_eq_left_of_isAddAbsorbed` read at `round₃₂` (a 3-line corollary of the
`ExecFloat.Binary.toReal_add_eq_roundAt` op-level refinement of FloatLib, since FloatLib's `Model.roundAt binary32` *is* `round₃₂`):
when `isAddAbsorbed s δ` fires and the sum is finite, `round₃₂(\mathrm{toReal}\,s + \mathrm{toReal}\,δ) =
\mathrm{toReal}\,s`. It uses no ULP query. The executable ULP is a separate result of the same module:
`ulpExp?` with `bpow_eq_ulp_of_ulpExp?_eq_some` (an answer equals `ulp₃₂`; the query answers on exactly
the finite fragment). Sorry-free (`[propext, Classical.choice, Quot.sound]`); the executable side is
*run* (`#guard`) at $`2^{25}` and $`10^8` in the `AdequacyExecBridge` example, which also confirms the
axiom profile. The binary64 `Adequacy` carrier stays the illustrative mirror (its binary32 ulp is
*emulated*); the runtime carrier that is certified is `Adequacy32`, below.
:::

:::theorem "thm_uq_runtime32" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy32.add_flag_sound") (tags := "capstone, proved")
*The runtime adequacy carrier is certified (Stage 3.3, closed from the runtime side).* `Adequacy32`
is the write-once adequacy carrier with `Float32` magnitudes and uncertainties, and its swamping test
is `isAddAbsorbed`-shaped: the at-risk uncertainty $`δ`, added to the binary32 sum $`v`, leaves it
bit-for-bit unchanged (`absorbed v δ`). When that flag fires on finite operands, the exact real sum
rounds back under $`\mathrm{round}_{32}`: $`\mathrm{round}_{32}(v + δ) = v`. So a verdict a model
run *emits* — not a verdict on a model of the runtime — is the specified
{uses "thm_uq_adequacy_verdict"}[A3] one, through {uses "thm_uq_exec_bridge"}[the executable↔spec bridge].
No `log2`/`exp2` (the `opaque` externs) appears; what stays trusted is exactly what FloatLib names:
the compiled `lean_float32_*` primitives agree with core's `Float32.Model`. The certificate is exactly
the flagged-`+` direction of {uses "thm_uq_adequacy_verdict"}[A3]: a raised flag means an absorbed
uncertainty. It does not certify a *clean* report, and the cancellation flag at `−` remains the
decidable rule backed by the $`ℝ`-level Sterbenz theorems, not by a runtime theorem.

*Uncertified vs. certified, made visible.* The binary64 `Adequacy` carrier's verdict is a claim about
a *picture*: a binary64 sum compared with an emulated binary32 spacing under the rule of thumb
$`u < ½\,\mathrm{ulp}_{32}`; nothing relates that sum to $`\mathrm{round}_{32}`, so the claim is
illustrative. `Adequacy32`'s verdict is a claim about the arithmetic in question, and the theorem
above says what it means. The two part ways exactly where a rule of thumb and IEEE rounding differ —
at a *tie*: an uncertainty of exactly half a ulp is not below the threshold, so the emulation reports
$`1 + (0 ± 2^{-24})` adequate, while genuine binary32 rounds the tie to even, absorbs it, and the
certified carrier flags it (and does not on the odd-mantissa neighbour $`1 + 2^{-23}`). The
`AdequacyCertified` example runs both carriers on the same kernel and `#guard`s the disagreement,
and instantiates `add_flag_sound` at the tie: $`\mathrm{round}_{32}(1 + 2^{-24}) = 1`.
:::

:::proof "thm_uq_runtime32"
Three theorems composed, each from a library the repo already depends on. Core 4.35 makes `Float32` a
structure over `Float32.Model`, so the runtime bit equality is `Float32` equality (`Float32.toBits_inj`,
Batteries). FloatLib's native bridge carries a finite `Float32` sum to the `ExecFloat.Binary 8 23`
sum (`ExecFloat.Binary.ofFloat32_add_of_isFinite`), so `absorbed v δ` *is* TorchLean's
`isAddAbsorbed (ofFloat32 v) (ofFloat32 δ)` (`Adequacy32.absorbs_of_absorbed`), and finiteness transfers
(`isFinite_ofFloat32`, via `Model.isFinite_toModel`). `exec_verdict_sound` then reads the absorbed
model sum as $`\mathrm{round}_{32}` of the exact real sum. `add_absorptions` ties the flag to the
report the carrier's `+` emits. Sorry-free, `[propext, Classical.choice, Quot.sound]` guarded; the flag
is *run* (`#guard`) at $`1 + 2^{-25}` (absorbed) and $`1 + 2^{-23}` (not).
:::

:::definition "def_uq_significance" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Adequacy.analyzeQ")
*The Axis-U significance yardstick (Stage 3.4).* Uncertainty propagation and numerical adequacy are
driven from *one* `InputDist` descriptor, and the GUM budget carries its metrological intent in the
*types*: an input standard uncertainty is a $`\mathrm{Quantity}\ k_i`, a
{uses "def_uq_sensitivity"}[sensitivity] $`c_i = \partial f/\partial x_i` a quotient
$`\mathrm{Quantity}\ (k_o/k_i)`, and their product — the *contribution* $`u_i(y) = |c_i|\,u(x_i)`,
the scale at which absorption becomes genuine information loss — a $`\mathrm{Quantity}\ k_o`, formed by
a term gated on $`(k_o/k_i)\cdot k_i = k_o` (the GUM units cancellation, a typechecking obligation).
`analyzeQ` instantiates one *carrier-raw* write-once kernel twice from that single descriptor list — at
the autograd carrier for the $`c_i`, and at the {uses "def_uq_adequacy"}[adequacy carrier] seeded from
the same descriptor — and returns a kind-typed budget, so a UQ-analyzed model is *simultaneously*
adequacy-checked at the scale its own uncertainty defines, with the roles kept distinct by kind.
:::

:::proof "def_uq_significance"
Realized (Stage 3.4, `Adequacy.Significance.analyzeQ` over `Uncertainty.Budget`; `analyzeQ32` is the
certified route — binary32 descriptors, the same budget on their exact widening, `analyzeQ32_budget`,
and the verdict at `Adequacy32`). The three budget
roles get kinds (`stdUncQ`, `sensitivityQ`, `contributionQ` gated by `ProductKind kₛ kᵢ kₒ`,
`combinedQ`); the model stays carrier-raw, so no kinded autograd is needed — the kinds are the
caller-declared overlay on the budget. On the Degenhardt descriptors the coupling reproduces
$`(c_i) = (5, 5, 2.25)`, the kinded contributions $`(c_i u_i) = (1.0, 1.30, 0.28)` at $`\mathrm{
measurandY}`, and their quadrature reproduces the GUM combined uncertainty $`u_c = 1.662359`
*exactly*; `#check_failure` probes make the conflations (sensitivity↔uncertainty, heterogeneous
quadrature, field swap) type errors. A $`10^8`-accumulator swamps a contribution
($`< \tfrac12\,\mathrm{ulp}_{32}(10^8) = 4`); the flag's soundness is the
{uses "thm_uq_adequacy_verdict"}[A3 verdict], and `contribution_absorbed_at_scale` applies it at the
contribution scale, sorry-free. (`ProductKind.ofRatio` is liberal, so the gate enforces the GUM shape
and forbids un-sanctioned mixing while the author asserts $`k_s = k_o/k_i`.) The budget is
carrier-generic (`Uncertainty.Budget` over `[NumCarrier R]`) — the *second* axis, orthogonal to the
kind: the same `combinedQ` runs at `ℝ` (to prove laws), at `Float` (to run), and at the
{uses "def_uq_adequacy"}[adequacy carrier], where its quadrature $`\sqrt{\sum u_i^2}` adequacy-checks
*itself* (the example flags a $`10^{-3}` contribution swamped beside a $`10^8` one).
:::

:::definition "def_uq_budget_dag" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.BudgetExpr")
*The kinded `×`/`÷` budget DAG (residual 2).* The {uses "def_uq_significance"}[significance wiring]
covers the *homogeneous-input* case — all inputs at one shared kind, one flat quadrature. A genuinely
heterogeneous multiply/divide model, each interior node with its own kind equation, needs the kind
gates *threaded through the expression*. `BudgetExpr R k` is a kinded `×`/`÷` expression whose every
`mul`/`div` node *carries its $`\mathrm{ProductKind}`/$`\mathrm{QuotientKind}` witness as a
constructor field*, so an ill-kinded expression is unwritable; and every interpretation — the plain
value `valueQ`, the node-local GUM propagation `propagateQ`, the flattened per-leaf `contribsQ` — is
built exclusively by the kind-gated $`\mathrm{Quantity.mul}`/$`\mathrm{Quantity.div}`, never a naked
carrier op re-stamped. The per-node GUM content is the product/quotient rows of GUM Table §4.4: at a
product the two quadrature terms are $`u_a|b|` and $`|a|u_b`, at a quotient $`u_a/|b|` and
$`(|y|u_b)/|b|`, the latter written through the transposed witness $`k = k_1/k_2 \Rightarrow k\cdot
k_2 = k_1` so the intermediate $`|y|u_b` is itself a kinded product, not unkinded scratch.
:::

:::proof "def_uq_budget_dag"
Realized (Stage 3.4 extension, residual 2; `Uncertainty.BudgetDag`, Mathlib/Torch-free,
carrier-generic over `[NumCarrier R]`). The transposed witness is `QuotientKind.toProductKind`
(`QuantityClassification`); the value component rides along unperturbed
(`propagateQ_value_eq_valueQ`). Deliberately no `add`/`sub` nodes — the homogeneous linear case is
already the {uses "def_uq_significance"}[flat kinded budget] fed by autograd sensitivities, so tree
`+`/`−` would be a second authoring of the same quadrature. Exercised on the block-density model
$`\rho = m/((l\cdot w)\cdot h)` (`UncertaintyExamples.BudgetDagDensity`): five distinct kinds through
one budget — untypeable under the significance wiring's single shared input kind — with `#guard`s
reproducing $`\rho = 2500`, the per-leaf contributions $`(1.0, 2.5, 5.0, 25.0)`, and
$`u_c = \sqrt{657.25} \approx 25.637`, and `#check_failure` probes making the operand swap, the
heterogeneous quadrature, and the kind-misplaced leaf type errors.
:::

:::theorem "thm_uq_budget_dag_collapse" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.BudgetExpr.propagateQ_unc_eq_combinedQ") (tags := "capstone, proved")
*The threaded propagation collapses to the flat quadrature.* Over `ℝ`, the uncertainty the
{uses "def_uq_budget_dag"}[budget DAG] accumulates node-by-node — a $`\sqrt{\ }` at every node,
re-squared by the parent — telescopes *exactly*, not up to a bound, to the flat
{uses "def_uq_significance"}[`combinedQ` quadrature] over the flattened per-leaf-occurrence
contributions. Relative to the flat single-quadrature baseline the DAG machine therefore adds
*threading only*, never a second combination rule: it is a conservative generalization of the kinded
budget, not a second authority over the same GUM content.
:::

:::proof "thm_uq_budget_dag_collapse"
Realized over `ℝ` (`Uncertainty.BudgetExpr.propagateQ_unc_eq_combinedQ`, in `BudgetDagLaws`), under a `NonnegUncs`
hypothesis (nonnegativity of every leaf uncertainty — statable only at the ordered proof carrier, the
core `NumCarrier` being deliberately branchless). Structural induction: `Quantity.ext` reduces each
node to a magnitude identity in the `sumSq` sum-of-squares vocabulary (`sumSq_append`, the scaled
families `sumSq_map_mul_left`/`_right`/`_div`), each child radicand re-expressed as $`\sqrt{S}\cdot
\sqrt{S}` (`Real.mul_self_sqrt`) and closed by `ring`. No divisor-nonzero hypotheses — division is
`ℝ`'s totalized $`x/0 = 0` and both sides degenerate identically. Sorry-free (`#print axioms` →
`[propext, Classical.choice, Quot.sound]`, pinned in `BudgetDagDensity`). Two textbook
relative-uncertainty corollaries (`mul_leaf_relative_quadrature`, `div_leaf_relative_quadrature`)
give $`(u_y/|y|)^2 = (u_a/|a|)^2 + (u_b/|b|)^2` for single nodes, there needing the nonzero-value
hypotheses relative uncertainty divides by.
:::

# Coverage intervals (R18)
%%%
tag := "coverage-intervals"
%%%

Once an output's uncertainty is a distribution, VIM 2.36–2.38 ask for a _coverage interval_ — a
probability attached to an interval about the mean. R18 discharges this in two tiers, graded by how
much is assumed about the distribution's shape. Both are stated over `ℝ` and depend only on the
`variance` the descriptor already carries; neither needs a _true value_ (the sense in which coverage
is provable while _accuracy_ — closeness to nature — is not). Deliberately out of scope: exact
_normal_ coverage (the 95% ↔ $`k \approx 1.96` statement), which needs the Gaussian CDF / error
function Mathlib does not provide, and any bridge to the executable `Float` sampler (the R15
exec↔spec axis).

:::definition "def_uq_stdUnc" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Coverage.stdUnc")
The *standard uncertainty* $`u = \sqrt{\mathrm{variance}}` (VIM 2.30) — the scale in which a coverage
interval is measured. It is the square root of the $`\kappa_2` the moment descriptor records.
:::

:::proof "def_uq_stdUnc"
Realized: `Coverage.stdUnc`, `Real.sqrt` of `ProbabilityTheory.variance`.
:::

:::theorem "thm_uq_coverage_chebyshev" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Coverage.coverageBound_stdUnc") (tags := "capstone, proved")
*Tier 1 — the distribution-free coverage bound.* For *any* distribution with a positive variance,
the interval of $`k` standard uncertainties about the mean, $`[m - k u,\, m + k u]`, has coverage
probability at least $`1 - 1/k^2`. This is the complement of Chebyshev's inequality and assumes
nothing about the distribution's shape. It is honest but conservative: $`k = 2` gives $`\ge 75\%`,
not the Gaussian $`95\%` — the famous figure is a shape assumption, out of scope. Uses
{uses "def_uq_stdUnc"}[the standard uncertainty].
:::

:::proof "thm_uq_coverage_chebyshev"
Realized over `ℝ`: `coverageBound_stdUnc`, from Mathlib's `meas_ge_le_variance_div_sq` by taking the
complement of the tail event (`prob_compl_eq_one_sub`) and substituting $`c = k u`. Sorry-free
(`[propext, Classical.choice, Quot.sound]`). The half-width form `coverageBound` ($`\ge 1 - (u/c)^2`
for half-width $`c`) is the underlying lemma.
:::

:::theorem "thm_uq_coverage_uniform" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Coverage.uniform_coverage_exact")
*Tier 2 — exact coverage for a bounded family.* For a uniform distribution on $`[m - δ, m + δ]`, the
coverage of the centred interval $`[m - h, m + h]` (with $`0 \le h \le δ`) is *exactly* $`h/δ` —
closed-form, from the distribution's definition, and tighter than the Chebyshev bound. A concrete
witness (the identity on `ℝ` under `volume` conditioned to the support) shows the hypothesis is
non-vacuous; the `Coverage` worked example checks the central half of a uniform on $`[-2, 2]` has
coverage exactly $`1/2`.
:::

:::proof "thm_uq_coverage_uniform"
Realized over `ℝ`: `uniform_coverage_exact`, from Mathlib's `pdf.IsUniform.measure_preimage` and
`Real.volume_Icc` (the intersection with the support is the sub-interval, and the ratio of Lebesgue
lengths is $`2h/2δ = h/δ`). Sorry-free (`[propext, Classical.choice, Quot.sound]`).
:::

# Conformity assessment (ISO/IEC Guide 98-4, JCGM 106:2012)
%%%
tag := "conformity-assessment"
%%%

A coverage interval says how far the measurand may lie from its estimate. It does not say what to
*do* with that at a limit, and that gap is where guard bands come from. The decision rule "accept
iff the estimate is below the limit" ignores the uncertainty entirely and runs a consumer's risk of
essentially 50 % at the limit; every practitioner therefore applies a margin, and the margin is
almost always a *chosen* factor rather than a derived one. A chosen factor cannot be checked,
cannot be shown to be too tight or too loose, and cannot shrink as evidence accumulates, so it
charges the first measurement's ignorance forever. ISO/IEC Guide 98-4 (JCGM 106:2012) is the
standard that closes the gap, and `Conformity.lean` is its executable face — Mathlib-free and
`Float`-carried like the `Evidence` module it builds on — with `ConformityLadder.lean` supplying,
over `ℝ`, the argument that a margin derived this way may safely tighten itself. No requirement of
the R1–R28 catalogue claims this layer; it sits beside R18 as what a coverage factor is *for* once
a limit is in view.

JCGM 106's vocabulary, as the module carries it. The *tolerance limit* $`T` (§3.3.4) is the
specified bound on permissible values of the measurand — given, not computed. The *acceptance
limit* $`A` (§3.3.8) is the bound the decision actually compares against. The *guard band*
$`g = |T - A|` (§3.3.10), applied inward, is guarded acceptance: the acceptance interval sits inside
the tolerance interval and the consumer's risk falls; applied outward it is guarded rejection. The
*specific consumer's risk* $`R_C(y)` (§9.5.2) is, for a measured value $`y` with standard
uncertainty $`u`, the probability that the measurand is past $`T` anyway; its counterpart, the
specific producer's risk, is the probability that a value rejected at $`A` would in fact have
conformed. Nothing here is a naked number: the limits are `Quantity k` values of the measurand, a
probability and a coverage factor ride distinct dimension-one kinds, so reading `1.96` as `0.95`
or comparing an estimate against a limit of another kind is a type error rather than a review
finding.

:::definition "def_uq_tolerance" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Conformity.Tolerance")
*Tolerance limits as roles.* A `Tolerance k R` is an optional `LowerBound k R` and an optional
`UpperBound k R` — the directional roles of `Bounds.lean`, not bare endpoints — so each limit can
only ever be used from its own side, and an absent bound is `none` rather than an infinity.
`Tolerance.admits` asks whether a *value* conforms (the question a measurement cannot answer, which
is why the rest of the module exists), and `Tolerance.guardedBy` derives the acceptance limits: it
subtracts a band from an upper limit and adds it to a lower one. That direction is forced by the
role, not chosen by convention, so "applied the guard band the wrong way and turned guarded
acceptance into guarded rejection" is not a mistake a caller can make while still typechecking.
:::

:::proof "def_uq_tolerance"
Realized: `Conformity.Tolerance` with `atMost`/`atLeast`/`ofIcc` constructors (scale-gated by
`OrderKind`, since a limit presupposes an order to be on one side of), `Tolerance.admits` through
each endpoint's own directional decider, and `Tolerance.guardedBy` gated by `DifferenceKind`, the
metrological licence to form the difference at all.
:::

:::definition "def_uq_guardBand" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Conformity.guardBand")
*The guard band* $`g = k\,u`, a quantity of the measurand's own kind. It is built through
`Quantity.mul` on `expansionLaw`, so the kind of the product is derived from a stated law — a
coverage factor is dimension one *in the role of expanding an uncertainty* — rather than asserted.
The input is a `Dispersion` and the output is not: a guard band *is* an expanded uncertainty, but
what it is used as is a displacement of a limit, and the change of role happens once, here.
`accepts` is then the decision — accept iff the estimate lies within the
{uses "def_uq_tolerance"}[guarded acceptance limits] — with the estimate and its uncertainty at
their roles, so the two cannot be exchanged into an inverted rule that guards enormously on a
small uncertainty and not at all on a large one. `assess` packages the whole thing: an evidence
record, a tolerance and a target risk in; the factor, the band, the acceptance limits, the
decision and the risk actually run out — the shape that makes the guard band an *output*.
:::

:::proof "def_uq_guardBand"
Realized: `Conformity.guardBand` as `Dispersion.expanded` unwrapped to a `Quantity`,
`Conformity.accepts` over `Tolerance.guardedBy`, `consumerRisk`/`producerRisk`/`riskAtLimit` as the
risks actually run, and `Conformity.assess` returning `none` — a refusal, not a factor nothing
justifies — when the evidence cannot support a coverage factor at the target risk.
:::

:::definition "def_uq_factorForRisk" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Conformity.factorForRisk")
*The band from a stated risk.* `factorForRisk` inverts §9.5.2: to hold the specific consumer's
risk at a one-sided acceptance limit to $`p`, the factor is $`k = \Phi^{-1}(1 - p)` — `none` unless
$`0 < p < 1`, since a risk of zero demands an infinite band and a risk of one is not a decision
rule. The factor stops being an input and becomes a consequence of a risk the operator names.
`riskForFactor` is its exact inverse, $`1 - \Phi(k)`, and prices a band somebody else chose.
Both are Gaussian, which is exact only when $`u` is *known*; `factorForEvidence` and
`riskForFactorAt` are the same pair at the evidence's own $`\nu` (a Student $`t` that *is* the
Gaussian at $`\nu = \infty`, so the correction appears and disappears by itself), and
`factorForRiskRectangular`/`riskForFactorRectangular` are the closed-form pair for GUM 4.3.7's
bounded posterior, which saturates at $`\sqrt{3}\,u` where the risk is exactly zero.
:::

:::proof "def_uq_factorForRisk"
Realized: `Conformity.factorForRisk` and `riskForFactor` through `Sampling.normalQuantile` and
`normalCDF`; `riskForFactorAt` through `Sampling.studentTCDF`, returning `none` when $`\nu` is
`NaN` or below one (fewer than two indications support no statement about a tail — the same
refusal `Evidence.coverageFactorOneSided` makes, not a Gaussian fallback); and the rectangular pair
around `rectangularFactorLimit`$` = \sqrt{3}`. The direction in which a small $`\nu` is dangerous is
the pricing one: at $`\nu = 4` a band of $`4.5\,u` buys $`5.4 \times 10^{-3}`, not the
$`3.4 \times 10^{-6}` a Gaussian reads off it.
:::

:::definition "def_uq_riskFromCosts" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Conformity.riskFromCosts")
*The risk from the costs, when nobody knows what risk to ask for.* Accepting a non-conforming value
costs $`C_a`; rejecting a conforming one costs $`C_r`; at a measured value the expected costs are
$`R_C\,C_a` and $`(1 - R_C)\,C_r`, so accepting is the cheaper action exactly while
$`R_C \le C_r/(C_a + C_r)`, and that break-even risk is the target to hand to
{uses "def_uq_factorForRisk"}[`factorForRisk`]. The two costs must be quantities of one kind, and the
step from their ratio to a probability is an authored crossing — nothing about a ratio of two
durations makes it a probability except the decision-theoretic argument. Strongly asymmetric costs
then *produce* the conclusion that is usually asserted: a wrong acceptance a hundred times as costly
as a wrong rejection gives $`p^* \approx 1\,\%` and a one-sided $`2.33\,u`, a derivation auditable in
a way "we used 0.9" is not.
:::

:::proof "def_uq_riskFromCosts"
Realized: `Conformity.riskFromCosts`, dividing through `costRatioIsRisk kc hc`, `none` unless both
costs are positive numbers.
:::

:::definition "def_uq_bandReading" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Conformity.BandReading")
*Reading a band that already exists.* `readBand g u` divides a deployed margin by the measurand's
own standard uncertainty — a quotient of two `k`-quantities, which `bandReadingLaw` declares to be
a coverage factor — and says what kind of thing the band is. A `BandReading` is one of three
constructors. `coverage factor risk`: a band at a few $`u` is a coverage statement, dispersion that
shrinks as evidence accumulates, and the risk it buys is attached. `systematic factor`: a band at
tens of $`u` is not — no risk target produces it under any posterior, so the margin is standing in
for a *systematic the model does not carry*, which does not shrink with evidence, and tightening it
as though it did is how a fleet walks into a correlated failure. `unstated`: the band cannot be read
at all. The two readable cases have opposite repairs, which is why the distinction is a constructor
and not a comment; `systematicThreshold` ($`6`, where the Gaussian risk reaches $`10^{-9}`) is the
judgement they turn on, taken as an argument so that it applies uniformly. `Evidence.readBand e g`
is the same reading taken against a record's own evidence, priced at its $`\nu` through
{uses "def_uq_factorForRisk"}[`riskForFactorAt`] instead of at the Gaussian limit, and declared in
`Evidence`'s namespace so the $`\nu` cannot be dropped at the call site. `BandReading.label`
forgets the evidence to a `BandReadingLabel` — the three-valued classification a report line or a
record field states.
:::

:::proof "def_uq_bandReading"
Realized: `Conformity.BandReading`, `BandReadingLabel`, `BandReading.label`, `systematicThreshold`,
`readBand` (pricing with `riskForFactor`) and `Evidence.readBand` (pricing with `riskForFactorAt`
at `e.dof`), both one-line calls into {uses "def_uq_classifyBand"}[`classifyBand`]. The band is a
plain `Quantity` and the `u` a `Dispersion`, which is what stops $`g/u` from being transposed into
$`u/g` — both well-kinded coverage factors, and the transposition turns a $`42\,u` systematic into
$`1/42` of a $`u` that every downstream rule would happily shrink.
:::

:::definition "def_uq_classifyBand" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.Conformity.classifyBand")
*The one band-classification rule, and the NaN rule inside it.*
`classifyBand g u hk systematicAt price` is the single place a band is classified: the guard
($`u` must be a positive number), the quotient $`g/u` through `bandReadingLaw`, the comparison
against the systematic threshold, and the pricing of a coverage statement through the `price`
function the caller supplies — `readBand` passes the Gaussian `riskForFactor`, `Evidence.readBand`
passes `riskForFactorAt` at the record's own $`\nu`. Nothing else differs between the two entry
points of {uses "def_uq_bandReading"}[the band reading].

*The NaN rule.* A coverage factor that is not a number — $`\infty/\infty`, an unbounded band over
an unbounded $`u` — reads as `unstated`, and so does any band read against a systematic threshold
that is not a number. The rule cannot be left to the comparison: `NaN ≤ t` and `NaN > t` are *both*
false, so a rule written "$`\le t` ⇒ coverage, else systematic" and the same rule written
"$`> t` ⇒ systematic, else coverage" classify the same band in opposite directions — one as a
systematic that must never be tightened, the other as a coverage statement every downstream rule
may shrink. Neither is right. `unstated` is chosen over the conservative `systematic` because a
systematic is a positive claim — a term the model does not carry — that a factor nobody can price
does not support; and over the permissive `coverage` because that is the reading whose repair,
tightening, is the dangerous one. A factor nobody can price is not a reading, and a threshold nobody
stated classifies nothing. Because the guard lives in `classifyBand` and both entry points are
one-line calls to it, no caller can re-derive the wrong direction; and for every factor and
threshold that *are* numbers the rule is unchanged — the guard falls through to exactly the
comparison it always made, so $`\infty/1` is still a systematic and the threshold itself is still
a coverage statement.
:::

:::proof "def_uq_classifyBand"
Realized: `Conformity.classifyBand`, with the `isNaN` guards on the threshold and on the quotient
ahead of the `>` comparison, and `none` from `price` (a $`\nu` nothing qualifies) also read as
`unstated`. The checked facts are the probes of `PropertyKindCalculus.Tests.Uncertainty.Evidence`,
each a `#guard` that fails the build if a reading moves: $`\infty/\infty` reads `unstated` through
`readBand` *and* through `Evidence.readBand` at $`\nu = 4` — the case where a second copy of the
rule had disagreed; $`41\,u` under a `NaN` threshold reads `unstated` through both; $`\infty/1`
reads `systematic`; $`4.5\,u` and $`4.39\,u` read `coverage` (at $`3.4 \times 10^{-6}` under the
Gaussian, $`5.4 \times 10^{-3}` at $`\nu = 4`) and $`41\,u` reads `systematic` through both; the
threshold $`6\,u` itself reads `coverage` at the Gaussian limit and at $`\nu = 4`; and a $`u` of
zero, or a $`u` qualified by $`\nu = 0.5`, reads `unstated`.
:::

:::theorem "thm_uq_acceptance_ratchet" (parent := "uncertainty") (lean := "PropertyKindCalculus.Uncertainty.ConformityLadder.riskAt_acceptanceLimit") (tags := "proved")
*Why an acceptance limit may be allowed to tighten itself.* Deriving the band from a stated risk and
pooling evidence so that $`u` falls gives a deployment that gets *less* conservative the longer it
runs — exactly the automatic loosening that should not be allowed near anything that can be killed
for using too much memory. Over `ℝ`, with the guarded upper acceptance limit $`A(u) = L - k\,u`:
the limit rises as $`u` falls and never past $`L`, so the mechanism is a ratchet with a ceiling;
and — the whole content — the specific consumer's risk *at* the acceptance limit is $`Q(k)` for
every $`u \neq 0`, independent of $`u`, because band and uncertainty shrink together and the
standardized deviate they are read at is exactly $`k`. A rule built for a target risk therefore
runs that target at every stage of evidence, the cold start included: with one Type B prior the
loop is safe and merely inefficient. What is not claimed: that the risk is unchanged by evidence is
a statement about the rule, not about the world — if the pooled $`u` is wrong, a
{uses "def_uq_classifyBand"}[`systematic` reading] is the one thing the loop must never tighten,
and a floor on $`u` is the operational guard the theorem leaves to the deployment.
:::

:::proof "thm_uq_acceptance_ratchet"
Realized over `ℝ` in `ConformityLadder`: `acceptanceLimit_antitone` and `acceptanceLimit_le` (the
ratchet and its ceiling), `riskAt_acceptanceLimit` (the invariance, by the algebra
$`(L - A(u))/u = k`, with the tail $`Q` an arbitrary function), `riskAt_acceptanceLimit_le` (the
target survives every update of $`u`), `riskAt_le_of_accepted` and
`riskAt_acceptanceLimit_antitone_in_factor` (needing only `Antitone Q`, which the Gaussian, $`t`
and rectangular tails all satisfy), and `acceptanceLimit_le_of_floor` (a floor on $`u` is a floor
on the limit).
:::

# Worked examples (checked facts)

Thirteen examples reproduce a headline number (or a theorem) as a `#guard`, so the
`UncertaintyExamples` library building under CI is what makes the claims true rather than
asserted — the project's reflection-tests discipline applied to metrology. The first two are the
Stage-0 reference numbers; the next two are the Stage-1 autograd and ladder facts; the next two are
the Stage-2 SSPRC pipeline and its ladder theorems; the last seven are the Stage-3 adequacy carrier,
its per-site theorems, the Stage-3.1 DAG capstone A3′, the Stage-3.2 binary32 Sterbenz, the
Stage-3.3 executable↔spec bridge, the Stage-3.4 Axis-U significance coupling, and the Stage-3.6
direct-simulation closure.

- `PropertyKindCalculus.UncertaintyExamples.DegenhardtFictive` — the non-linear fictive model
  $`Y = (X_1 + X_2^2)\,X_3` of Degenhardt
  {Manual.citep degenhardt_efficient_alternative_to_monte_carlo}[] §3.1, with a normal, a uniform,
  and a triangular input. The Monte Carlo reference gives $`E(Y) \approx 11.60`,
  $`u(Y) \approx 1.70` (matching the paper's $`11.5875`, $`1.691`); the reference value
  $`R = f(E(X)) = 11.25`, and the gap $`E(Y) - R = 0.34` is the non-linearity signature of the
  $`X_2^2` term — exactly what the linearized rungs cannot see. The GUM cross-check gives
  $`u_c \approx 1.662`, visibly *under* the Monte Carlo value: the linearization drops the
  curvature, which is the whole motivation for the higher rungs.
- `PropertyKindCalculus.UncertaintyExamples.WillinkGaugeBlock` — the gauge-block calibration of
  Willink {Manual.citep willink_evaluation_of_measurement_uncertainty_based_on_moments}[] Table 4
  (the GUM example H.1), evaluated by the cumulants method: combining the six error variables'
  variances and fourth cumulants gives $`u_Y = 33.4\,\mathrm{nm}`, excess $`\gamma_Y = 0.124`, and
  a 99% expanded-uncertainty half-width $`h_{0.99} = 87.6\,\mathrm{nm}` — 5% narrower than the GUM
  procedure's 93 nm at the same coverage, because the (mostly negative) fourth cumulants pull the
  tails of the output toward normal. That narrowing *is* the difference between the GUM rung and
  the Willink rung, reproduced as a checked number.
- `PropertyKindCalculus.UncertaintyExamples.DegenhardtSensitivity` — the Stage-1 autograd bridge on
  the *same* fictive kernel: interpreting it at the reverse-mode tape carrier returns the
  sensitivity coefficients $`(c_1, c_2, c_3) = (5, 5, 2.25)` to machine precision (matching the
  hand-computed $`\partial Y/\partial X_i` at the means), and feeding them through `gumStdUnc`
  reproduces $`u_c = 1.662` exactly — the write-once model differentiated with no rewrite.
- `PropertyKindCalculus.UncertaintyExamples.LadderNesting` — T1/T2 applied to a concrete
  all-Gaussian term list over `ℝ` (`gum = willink|κ₄=0` as a closed proof term, `#print axioms`
  confirming no `sorryAx`), together with the executable `Float` shadow of the collapse: for
  normal-only inputs the Willink 95% half-width is exactly $`1.96\,u_c`.
- `PropertyKindCalculus.UncertaintyExamples.DegenhardtSsprc` — the Stage-2 SSPRC pipeline on the
  *same* fictive model {Manual.citep degenhardt_efficient_alternative_to_monte_carlo}[]: 100
  systematic samples per input (300 model evaluations against the Monte Carlo reference's 20 000, a
  factor $`\approx 67`) recover $`E(Y) = 11.5875` — including the non-linear $`+0.3375` offset the
  linearized rungs cannot produce — and $`u(Y) \approx 1.69`, closer to the Monte Carlo value than
  GUM's 1.662; the actual convolution (`runConv`) reproduces the moment read-off to machine precision.
- `PropertyKindCalculus.UncertaintyExamples.SsprcNesting` — the T3/T4/T5 ladder theorems applied to
  two concrete centered distributions over `ℝ`: convolution adds their cumulants (T5), the convolved
  combined deviation has exactly the Willink cumulants $`(41, -1186)` (T3), and an all-centered
  (affine) input list yields a centered combined deviation, so $`E(Y) = R` (T4) — with `#print axioms`
  confirming no `sorryAx`.
- `PropertyKindCalculus.UncertaintyExamples.AdequacySwamping` — the executable `Adequacy` carrier on
  two write-once kernels: `bias + x` with a small input uncertainty is flagged *swamped* under a large
  accumulator ($`10^8`, where $`\tfrac12\,\mathrm{ulp}_{32} = 4 > 1`) and certifies *clean* under a
  small one ($`100`); `a − b` of near-equal uncertain operands is flagged *catastrophic cancellation*
  (relative uncertainty ≥ 100%) and certifies clean when the operands are well separated — the same
  kernel, checked for free at each configuration.
- `PropertyKindCalculus.UncertaintyExamples.AdequacyLadder` — the adequacy theorems A1 (absorption,
  $`\mathrm{round}_8(80+1) = 80`), A2 (Sterbenz, $`3 - 2` of two `FLX 24` numbers is `FLX 24`), and A3
  (the verdict biconditional) applied to concrete values over `ℝ`, with `#print axioms` confirming no
  `sorryAx`.
- `PropertyKindCalculus.UncertaintyExamples.AdequacyDag` — the Stage-3.1 capstone A3′ instantiated on
  concrete model DAGs (a three-input accumulator, an add/sub variant, a deeper five-input tree): the
  `FP32` measurand's variation over an input box equals the `ℝ` one up to the DAG-additive rounding
  budget, and *exactly* when no site rounds (flag-free) — again with `#print axioms` confirming no
  `sorryAx`.
- `PropertyKindCalculus.UncertaintyExamples.AdequacySterbenz32` — the Stage-3.2 A2 lift to the genuine
  binary32 format: $`\mathrm{round}_{32}(u - v) = u - v` and $`(a - b).\mathrm{val} = a.\mathrm{val} -
  b.\mathrm{val}` for near-equal representable binary32 values (so the `sub32_within_half_ulp` bound
  collapses to zero), tied back to the self-contained `FLX 24` fact — with `#print axioms` confirming
  no `sorryAx`.
- `PropertyKindCalculus.UncertaintyExamples.AdequacyExecBridge` — the Stage-3.3 executable↔spec
  bridge: the ULP query `ulpExp?` and absorption test `isAddAbsorbed` *run* on concrete float32 bit
  patterns (`#guard`: at $`2^{25}` the ULP is `4`, so a perturbation of `1` is absorbed and `4` is
  not; at $`10^8` the ULP is `8`, so `1` is absorbed and `8` is not), while `exec_verdict` *proves*
  that whenever the kernel reports absorption the exact real sum rounds back under $`\mathrm{round}_{32}`
  — the computed verdict equal to the specified one, with `#print axioms` confirming no `sorryAx`.
- `PropertyKindCalculus.UncertaintyExamples.AdequacyCoupling` — the Stage-3.4 kind-typed coupling: one
  `analyzeQ` on the Degenhardt descriptors yields kinded contributions
  $`(c_i u_i) = (1.0, 1.30, 0.28)` at $`\mathrm{measurandY}` whose quadrature reproduces the GUM
  combined uncertainty $`u_c = 1.662359` *exactly*, and certifies the model adequate at that scale;
  `#check_failure` probes make the metrological conflations (sensitivity↔uncertainty, heterogeneous
  quadrature, `CouplingResultQ` field swap) type errors; and a $`10^8`-accumulator swamps a contribution
  (one absorption), with `contribution_absorbed_at_scale` applying the A3 verdict at that scale,
  `#print axioms` confirming no `sorryAx`.
- `PropertyKindCalculus.UncertaintyExamples.AutogradDirectSim` — the Stage-3.6 closure instantiated
  concretely: the compiled product graph
  $`x_0 \cdot x_1` with `direct_PR_soundness_compiled` (the runtime dense reverse pass succeeds and
  its input-prefix realises the adjoint of the Fréchet derivative) and its inhabited forward
  simulation; a two-leaf runtime tape whose shape-total-closure hypothesis is discharged
  constructor by constructor; and, via the eager-provenance addendum, `EagerBuilds` witnessing
  recorded `mul`, `sub` and `exp` tapes with `direct_PR_soundness_eager` giving the endpoint — no
  compilation involved — with `#print axioms` pinning the classical trio only.
