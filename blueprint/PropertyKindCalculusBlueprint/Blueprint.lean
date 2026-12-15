import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import PropertyKindCalculusBlueprint.Chapters.HCP
import PropertyKindCalculusBlueprint.Chapters.Spine
import PropertyKindCalculusBlueprint.Chapters.Capstones
import PropertyKindCalculusBlueprint.Chapters.Foundations
import PropertyKindCalculusBlueprint.Chapters.DedicatedKind
import PropertyKindCalculusBlueprint.Chapters.Units
import PropertyKindCalculusBlueprint.Chapters.Dimension
import PropertyKindCalculusBlueprint.Chapters.Interaction
import PropertyKindCalculusBlueprint.Chapters.FunctionCalculus
import PropertyKindCalculusBlueprint.Chapters.Extensivity
import PropertyKindCalculusBlueprint.Chapters.ObjectTypes
import PropertyKindCalculusBlueprint.Chapters.WriteOnce
import PropertyKindCalculusBlueprint.Chapters.VerifiedFramework
import PropertyKindCalculusBlueprint.Chapters.MetrologicalModularity
import PropertyKindCalculusBlueprint.Chapters.Uncertainty
import PropertyKindCalculusBlueprint.Chapters.Iso80000
import PropertyKindCalculusBlueprint.Chapters.ScaleSpanning
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part3
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part4
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part5
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part6
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part7
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part8
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part9
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part10
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part11
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part12
import PropertyKindCalculusBlueprint.Chapters.Iso80000Part13
import PropertyKindCalculusBlueprint.Chapters.CrossReferences
import PropertyKindCalculusBlueprint.Chapters.StandardsReference
import PropertyKindCalculusBlueprint.Chapters.UsingTheLibrary
import PropertyKindCalculusBlueprint.Chapters.ModelTemplate
import PropertyKindCalculusBlueprint.Chapters.DeploymentTemplate
import PropertyKindCalculusBlueprint.Chapters.Terminology
import PropertyKindCalculusBlueprint.ItemIndex
import PropertyKindCalculusBlueprint.TraceabilityTable
import PropertyKindCalculusBlueprint.Figures
import PropertyKindCalculusBlueprint.References
import PropertyKindCalculusBlueprint.Version

open Verso.Genre
open Verso.Genre.Manual
open Informal
open PropertyKindCalculusBlueprint
open PropertyKindCalculusBlueprint.ItemIndex
open PropertyKindCalculusBlueprint.Traceability
open PropertyKindCalculusBlueprint.Version

/-- The per-part tally of catalogued quantity kinds, computed live from each
part's `catalogue` so the front-page counts cannot drift from the formalized
standards. -/
def isoTally : DocTable := tallyTable [
  (PropertyKindCalculus.Iso80000.Part3.source, PropertyKindCalculus.Iso80000.Part3.catalogue),
  (PropertyKindCalculus.Iso80000.Part4.source, PropertyKindCalculus.Iso80000.Part4.catalogue),
  (PropertyKindCalculus.Iso80000.Part5.source, PropertyKindCalculus.Iso80000.Part5.catalogue),
  (PropertyKindCalculus.Iso80000.Part6.source, PropertyKindCalculus.Iso80000.Part6.catalogue),
  (PropertyKindCalculus.Iso80000.Part7.source, PropertyKindCalculus.Iso80000.Part7.catalogue),
  (PropertyKindCalculus.Iso80000.Part8.source, PropertyKindCalculus.Iso80000.Part8.catalogue),
  (PropertyKindCalculus.Iso80000.Part9.source, PropertyKindCalculus.Iso80000.Part9.catalogue),
  (PropertyKindCalculus.Iso80000.Part10.source, PropertyKindCalculus.Iso80000.Part10.catalogue),
  (PropertyKindCalculus.Iso80000.Part11.source, PropertyKindCalculus.Iso80000.Part11.catalogue),
  (PropertyKindCalculus.Iso80000.Part12.source, PropertyKindCalculus.Iso80000.Part12.catalogue),
  (PropertyKindCalculus.Iso80000.Part13.source, PropertyKindCalculus.Iso80000.Part13.catalogue)
]

def sysmlComparisonTable : DocTable := mdTable true
  ["Aspect", "SysML v2 (2026-04)", "PropertyKindCalculus"]
  [
  ["Root organizing axis",
   "value representation (tensor order, frame)",
   "kind-of-property (Dybkær)"],
  ["A *kind of quantity* is…",
   "a leaf subtype of `ScalarQuantityValue`",
   "a first-class type index, `Quantity (k : KindOfProperty)`"],
  ["Role of dimension",
   "the discriminator for commensurability, on the reference",
   "a forgetful functor `dim`; certifies, never decides"],
  ["Two kinds, one dimension (vwc vs gwc)",
   "indistinguishable",
   "distinct by construction"],
  ["Adding a length to a mass",
   "well-typed (`Scalar × Scalar → Scalar`)",
   "a type error"],
  ["Scalar / vector / tensor, frames, transforms",
   "first-class and rich",
   "an orthogonal index (R20): Cartesian frames, three variances, invariance proved; \
    curvilinear and the covariant/contravariant split still owed"],
  ["Algebraic laws",
   "a modelling library; none machine-checked",
   "proved theorems (preorder, homomorphism, monotonicity)"]
  ]

#doc (Manual) "A Property Kind Calculus for Metrology: proving quantity and unit laws in Lean, from ISO/IEC 80000 to measurement uncertainty" =>
%%%
shortTitle := "A Property Kind Calculus for Measurement Metrology"
authors := ["Nicolas F. Rouquette", "Xiaolan Xu"]
authorshipNote := "Jet Propulsion Laboratory, California Institute of Technology"
tag := "property-kind-calculus"
%%%

Measurement begins with a judgment that two properties are _mutually comparable_ — that
it is meaningful to ask which of them is the greater, or by how much. Dybkær's ontology
on property {Manual.citep dybkaer_ontology_on_property}[] takes that judgment as
primitive and names what underwrites it: a _kind-of-property_ is the "common defining
aspect of mutually comparable properties" (§6.19). That is the first commitment,
*comparability*: which properties are mutually comparable is something a model _states_,
not a coincidence a reader may infer. Nearly everything else about a quantity hangs on
it — the _scale_, which fixes whether $`=,<,+,\times` are so much as defined between two
values; the _unit_, which is one chosen value of one kind and of no other; and whether
the values of the parts of a system bear on the value of the whole.

What a _dimension_ contributes is real, and bounded. It records the SI base-quantity
exponents of a kind and nothing else, and it records them homomorphically: the exponents
of a product add. That is enough for dimensional analysis to do its work — to reject a
length added to a time, to catch the formula that returned a rate where a total was
wanted, to constrain the form of a law before its coefficients are known — by arithmetic
alone, with no knowledge of what the quantities are quantities _of_. It is a genuine
invariant, and worth keeping.

What a dimension cannot do is separate two kinds it sends to the same point, and the map
that sends them is many-to-one by construction. Torque and energy both carry
$`\mathrm{M\,L^2\,T^{-2}}`, so no dimension check tells them apart. The limiting case is
the quantities of _dimension one_
{Manual.citep dybkaer_units_for_quantities_of_dimension_one}[], the ones usually called
dimensionless: every ratio of like quantities lands on the single point $`1`. Volumetric
and gravimetric water content, relative permittivity, reflectivity, and all 115
characteristic numbers of ISO 80000-11 — Reynolds, Mach, and Prandtl among them — arrive
there together. Inside that fiber dimensional analysis has no discriminating power left
at all: it sees one type, _a real number_, for the whole family, and every substitution
of one member for another is dimensionally correct. A language that checks dimensions
therefore checks a necessary condition and reports it as a sufficient one — and what it
admits, a gravimetric water content where a volumetric one was meant or a reflectivity
where a permittivity was, does not halt the computation. It changes the number the
computation returns.

A kind is a kind _of_ something, and the second commitment, *the bearer*, concerns what
that something is. Lowe's four-category ontology
{Manual.citep lowe_four_category_ontology}[] supplies the categorial frame Dybkær's
vocabulary implies but never names. Two cuts make the four categories — universal
against particular, and _substantial_, a thing, against
_non-substantial_, a way a thing is — and every term of measurement lands in exactly one
of the quadrants they produce. Here is Lowe's square (his Fig. 7.1), with the calculus's
identifier for each corner set beneath his own term and its mechanism on each edge:

:::svg_figure "ontological-square" PropertyKindCalculusBlueprint.Figures.loweSquare
Lowe's ontological square with the calculus's identifiers at its corners and its
mechanisms on its edges.

The two heavy edges are the two type indices of an individual quantity — the object index
`o` along the bottom and the kind index `k` down the right — and the plates behind the
_Modes_ corner are the carrier `R`, which indexes that corner alone. Each corner's instance
slot is left empty; a model fills it.
:::

The four corners, taken in the order the square draws them, top row first (the numbers
are Lowe's):

- *(3) Kinds — the substantial universal.* A _sort of system_: soil, a reference cell, an
  antenna. What a thing is, said once for all things of that sort.
- *(4) Attributes — the non-substantial universal.* A _kind-of-property_, the
  *comparability* commitment above: volumetric water content in general, torque in
  general.
- *(1) Substances — the substantial particular.* The _system_ at hand: this soil column,
  under this footprint, at this hour. Particular systems are the _objects_ of
  measurement — whatever a measured value is a value _of_ — and object is the word the
  rest of this document uses for a substance.
- *(2) Modes — the non-substantial particular.* An _individual quantity_: the volumetric
  water content of _that_ column. Neither the general kind nor a bare number.

And the three relations, which are why this is a square and not a list of four boxes:

- *Instantiation* runs down the sides, universal to particular: a sort of system is
  instantiated by the systems of that sort, a kind-of-property by the individual
  quantities of that kind. Both edges are declared by a model; neither is inferred.
- *Characterization* runs across each row, left to right, substantial to
  non-substantial: below, a system is characterized by the individual quantities it
  bears; above, a sort of system is characterized by the kinds-of-property that apply to
  it — the edge along which a kind may be _dedicated_ to a sort, water content _of soil_
  rather than water content at large. A dimension has no counterpart for either.
- *Exemplification* is the diagonal, and it is derived rather than primitive: an object
  exemplifies an attribute by going either way around the square, so the calculus needs no
  construct joining an object directly to a kind.

Two consequences are load-bearing. First, an individual quantity is a _mode_ — the length
of _this_ pencil, not length in general — so a magnitude detached from what it
characterizes is a number rather than a quantity, and the general kind is never the same
entity as the individual measurement. Second, characterization is not parthood: properties
characterize objects, they do not compose them. Dybkær says as much in his own voice,
refusing a partitive reading of the object–property relation on the ground that a
duplicate object cannot be produced by putting an object's properties together (§2.23.3).

Keeping those relations apart raises the third commitment, *composition* — the one an
unstated convention damages most: what a carving of a system into parts does to a value.
Marmodoro's distinction is that "physical structure unites; while metaphysical structure
unifies", and that "wholes are not always unities"; a physical structure brings no
principle of counting with it:
"Alternative carvings of the world deliver alternative numbers of entities"
{Manual.citep marmodoro_whole_but_not_one}[]. A description of a whole into parts is one
carving among many, and no arithmetic follows from having made it. That the masses of
the parts sum to the mass of the whole while the volumes of mixed liquids do not is a
claim about the kind — refutable by a measurement, and therefore worth proving rather
than assuming.

Each of the three is a claim about the world rather than a convention adopted for
convenience: a model states it, and a measurement can refute it.

- *Comparability.* Which properties share a kind-of-property, and may therefore be
  compared, added, or given a common unit. Put torque and energy under one kind — their
  dimensions raise no objection — and the model licenses a sum that denotes nothing.
- *Bearer.* What each kind is a kind _of_: the sort of system it is dedicated to, and the
  object an individual quantity characterizes. Leave it unstated and one system's water
  content stands in for another's without complaint.
- *Composition.* What a carving of a system into parts does to a value — which kinds
  aggregate over that carving, and by what law. Assume additivity everywhere and the
  volumes of mixed liquids refute the model.

A metrology _taxonomy_ answers a different question. It records which kinds exist, with
their dimensions and defining relations — a list of entries, and no list forbids the sum,
dedicates the kind, or fixes the aggregation law. What has to be added is the _calculus_
that operates on those kinds: dimension arithmetic, the algebra of which kinds interact
and to what, operations gated by scale, aggregation laws quantified over every carving;
_parametricity_ enough that one model definition survives the several numeric carriers a
quantity must inhabit; and a logic in which each such law is _proved_ rather than
documented.

We present PropertyKindCalculus (PKC) {version}[], a machine-checked formalization, in
the Lean 4 proof assistant, of Dybkær's seminal contribution to metrology — read through
Lowe's square — and of several recent developments in this field
(Flater {Manual.citep flater_architecture_for_software_assisted_quantity_calculus}[],
Willink {Manual.citep willink_evaluation_of_measurement_uncertainty_based_on_moments}[], and
Degenhardt {Manual.citep degenhardt_efficient_alternative_to_monte_carlo}[]). PKC makes a
kind a first-class type, kind-incompatible arithmetic a compile-time error, and
classification a proof obligation. Of twenty-eight metrology requirements, twenty say
something that is either true or false of the calculus — that two kinds of the same
dimension stay distinct, that converting a value to another unit and back returns it
unchanged — and every one of those is proved as a theorem the Lean kernel checks. The
other eight ask a different question: not whether something is true, but whether the
language can express it at all — that a general kind and an individual quantity are
different sorts of thing, that a unit is one chosen value of one kind. Each of those is
met by a definition that compiles, and a type error is what its failure would look like.
The standard is the test: all eleven quantity-and-unit parts of ISO/IEC 80000, item by
item, 700+ kinds with checked dimensions and proved defining relations. Because a PKC
model is carrier-polymorphic and its measurement uncertainty is an additive descriptor,
one model definition serves proof, calculation, sensitivity analysis, and uncertainty
quantification: what changes between the four is the carrier the model is instantiated
at, never the model. That is the design principle we abbreviate _write once, correctly;
go fast, automatically_. Measurement uncertainty, its propagation, and the coverage of
the resulting interval are thereby machine-checked, while _accuracy_ against nature —
which needs a true value the kernel never has — remains an empirical matter; the
boundary is exact, not rhetorical. The result is a modeling discipline whose
specification documents — rendered from the checked sources — are verifiable rather than
merely descriptive.

PKC is a library, and where it stands among the libraries it requires is worth drawing
before anything is proved about it. A domain model written in the calculus traces its trust
down through PhysLib, for dimensions and units, and cslib, for the labelled transition
systems in which the {ref "capstones"}[capstone chapter] states its bisimulation — the two
peers on Mathlib — and through TorchLean, with FloatLib under it, for the tensor carriers and
the executable float word, to Mathlib and then to the Lean kernel with its three classical
axioms, the one band that is believed rather than derived, checked, or enumerated:

:::svg_figure "architecture-cake" PropertyKindCalculusBlueprint.Figures.architectureCake
The stack a domain model's trust traces down through: PhysLib and cslib as peers on
Mathlib, TorchLean with FloatLib beneath it, and the Lean kernel at the floor.

Each band says what it costs a reviewer in trust, and a filled square marks a property the
build checks. The figure is a picture of a dependency graph — who requires whom, as the
package manifests record it — and carries no measured claim of its own.
:::

This blueprint is the design map for that formalization: every theorem node names the
declaration that discharges it and reports that declaration's checked status, with the
headline results tagged *capstone*. The dependency graph and a status summary come at the
end.

What can the calculus _do_ — what guarantee does a model earn by being written in it,
stated as a theorem whose hypotheses the build discharges? Three capstone theorems answer
that question, and they are the subject of {ref "capstones"}[the capstone chapter]: the
_seal of a module_ — once its gates are declared, no other raw datum reaches its outputs;
the _seal of the computation_ — the same guarantee for the code at every carrier, with
every kind change under an occurrence the source states; and _dimensional homogeneity_ —
dimension is a homomorphism along every path of a well-formed model. That chapter was
written blueprint-first: the properties were architected and their proofs sketched there
before the declarations were written, and every node now links the declaration that
discharges it.

The whole blueprint is also available as a single paginated document:
[download the PDF](PropertyKindCalculus-Blueprint.pdf).

The generated API reference for the checked sources is published alongside it:
[browse the API documentation](api/index.html). Declarations carrying {ref "annotation-pkc-math"}[`@[pkc_math]`] render
their defining equation as typeset mathematics there, next to the Lean source it was
derived from.

*Acknowledgment.* The task "ROSE-L Soil Moisture Retrieval Using the SMAP and NISAR
Algorithm", along with this research, was carried out at the Jet Propulsion Laboratory,
California Institute of Technology, under a contract with the National Aeronautics and
Space Administration.

# List of figures
%%%
tag := "figures"
number := false
%%%

The document's figures, numbered in the order they appear; each entry links to its figure
and names the section it stands in.

:::figure_list
:::

# What PropertyKindCalculus provides

This project addresses *twenty-eight requirements* about formalizing _metrology_ — the
science of measurement — and discharges most of them as machine-checked theorems
rather than prose. A substantial part of the library is grounded directly on the
published *ISO and IEC 80000* metrology standards — _eleven_ of the thirteen parts (every
part but the two general ones, 1 _General_ and 2 _Mathematics_), catalogued item by item.
The table below is generated directly from the formalized catalogues, so its per-part
counts and total stay in step with the Lean source:

:::iso_doc_table isoTally
:::

## The paradigm: metrological provenance as taint tracking
%%%
tag := "paradigm"
%%%

The calculus is easiest to see through an analogy with _taint analysis_ in software
security. A taint analyzer marks what a program reads from outside as _tainted_, follows it
through the code, and reports where tainted data reaches a sink that must only ever see
trusted data. Read metrologically:

- A raw number is _tainted_. It could be a value of any kind — a velocity, an acceleration,
  a reflectivity — so nothing downstream may rely on what it means.
- A kinded quantity, `Quantity k R`, is _clean_. Its kind `k` is in its type, so everything
  downstream may rely on it, and the kind is what every operation on it is checked against.

Taint analysis tracks untrusted data through source code; the calculus tracks kinded
quantities through the _kind algebra_. Here the analogy breaks in the calculus's favor. A
taint analyzer has to approximate how data flows through a program, whereas here the kind
rides in the type and the elaborator propagates it exactly, with nothing to approximate.
What a taint analyzer must still be told — where data enters, where it leaves, and where
trust is granted by hand — is exactly what an author still declares, and each declaration
is an annotation the machine checks:

- *Sources.* Raw data enters through {ref "annotation-kindIngest"}[`@[kindIngest]`], a
  {deftech}[checked ingest]{index}[checked ingest] — a mint admitted by a check; an
  adjudicated constant — a cited coefficient, a threshold — enters as a
  {deftech}[constant mint]{index}[constant mint] through
  {ref "annotation-kindConst"}[`@[kindConst]`].
- *Sinks.* A kinded value leaves the calculus as a bare number at an
  {deftech}[emission]{index}[emission], through
  {ref "annotation-kindEmission"}[`@[kindEmission]`]: a deploy driver, a serializer, the
  parity apparatus the erasure theorems are stated over.
- *Trust granted by hand.* A value that already carries one kind and is re-typed as
  another, with no law of the algebra to derive it, is a {deftech}[crossing]{index}[crossing],
  tagged {ref "annotation-kindCrossing"}[`@[kindCrossing]`]; representation plumbing that drops to
  the carrier without changing the kind is a {ref "annotation-carrierVocab"}[`@[carrierVocab]`].

Between the sources and the sinks nothing is declared, because nothing needs to be: a kind
reached through a law of the algebra is _derived_, at a site the elaborator checked. That
leaves three ways a value comes to carry a kind — its {deftech}[evidence tier]{index}[evidence tier] —
and the provenance layer names them (`Provenance.IntroTier`):

- `derived` — through a law, such as `ProductKind massK velocityK momentumK`. No judgment
  is made at the use site; it was made once, when the edge was registered, and the
  {ref "edge-audits"}[edge audits] enumerate the edges.
- `gated` — through a check. A `KindAdmissible` instance gives a predicate on the raw value,
  `Quantity.certify` runs it, and the check is the declaration's evidence. It is necessary,
  not sufficient: no predicate on bits can establish that a number is a velocity rather than
  an acceleration.
- `attested` — through no check at all. `Quantity.attest "why" m` is definitionally the raw
  value `⟨m⟩`; the author states the classification claim, and the reason string, harvested
  into the audit, is the only content.

An {deftech}[attestation]{index}[attestation] is a _hypothesis_ of the model, not an axiom of the calculus. The distinction
is the one Lean draws. An axiom is global — stated once, available to every proof, and a single
false one makes everything provable — whereas a hypothesis is local to the statement that
carries it, and a theorem with thirty of them is unremarkable. A model of any size carries
dozens of attestations, because every place a number's kind rests on the author's knowledge
rather than on a law or a check is one: an identification of a retrieved variable with the
forward model's own, a convention such as NaN for no value, a re-entry from a table fetch the
calculus cannot see, an operation the algebra has no edge for. Like a hypothesis, an attestation
does no work in the computation — `Quantity.attest "why" m` is `⟨m⟩` — it licenses an
interpretation, and the reason is its whole content.

The axiom's part is not played by the calculus. The core postulates nothing about any
particular kind: its foundation is Dybkær's ontology of property ({ref "foundations"}[Foundations]),
and what it fixes — which operators a scale admits, that two kinds meet only under a witnessed
law, that dimension is forgetful — is designed and proved. The system of quantities the calculus
is instantiated with is ISO 80000's ({ref "iso80000"}[the standards catalogue]): a width is a
kind of length, speed is path length per duration, each entry cited to its item. That is an
axiomatization in the mathematician's sense — a system adopted by the consensus of the
community whose subject it is, not a list of assumptions — and the calculus checks each
transcribed relation: its scale preconditions close by `rfl`, and the catalogued dimensions are
confirmed against it by computation. A domain model extends that system with kinds and
relations of its own, and those are the postulates {ref "trust-model"}[the trust model] prices:
authored, reviewed, and refutable wherever their kinds carry a dimension. Its attestations are
its hypotheses.

For a theorem, the hypotheses stand gathered in its statement. A model scatters them over its
source, and the {deftech}[boundary audit]{index}[boundary audit]
({ref "boundary-family"}[the boundary family]) gathers them back: `#kind_boundary_audit
ns …` lists every boundary site in a namespace — each entry, exit and crossing, with its tier
and, for an attestation, its harvested reason — so the pinned report is the model's _statement_,
the list of what it assumes. Pinned under
[`#guard_msgs`](https://lean-lang.org/doc/reference/latest/Interacting-with-Lean/#hash-guard_msgs),
an entry point nobody declared fails the build — not as a type error, since a raw `⟨x⟩`
typechecks, but because the audit refuses it. The discipline is a referee's, not a no-axiom
rule: derive what a law derives, check what a check can establish, and state everything else.
Its end state is not zero attestations but zero _unstated_ ones. And the honest limit is a
hypothesis's: a false one leaves every downstream step valid and the conclusion worthless. It
typechecks, appears as one line in the pinned report, and is exactly as good as the reading of
that line — the reader is the caller who discharges it.

## The calculus at a glance
%%%
tag := "calculus-at-a-glance"
%%%

The chapters that follow develop each piece in full, every node linked to the declaration
that discharges it. This is the map, in the order the pieces rest on one another.

- *A kind is a type-level index.* `Quantity k R` is a magnitude in the carrier `R` at the
  kind `k`. Two quantities are comparable, addable, or given a common unit exactly when
  their kinds agree, and a kind of dimension one is as distinct from its neighbors as a
  length is from a mass. Which operators a kind admits at all — order, difference, ratio —
  is fixed by its _scale_; specialization (a radius _is a_ length) is a lattice on kinds,
  and instantiation (this pencil's length) is term-of-type, never subtyping
  ({ref "proved-spine"}[The proved spine]).
- *A kind is a kind of something.* The sort of system a kind is dedicated to and the object
  an individual quantity characterizes are the two sides of Lowe's square
  ({ref "foundations"}[Foundations], {ref "dedicated-kind"}[Dedicated kinds-of-property]),
  and a value can carry the object it characterizes in its type, so one soil column's water
  content cannot stand in for another's ({ref "object-types"}[The object type]).
- *Two kinds meet only under a law.* `ProductKind k₁ k₂ k` and `QuotientKind k₁ k₂ k` are
  the authored edges of the {ref "interaction-algebra"}[interaction algebra] — the ISO 80000
  defining relations are stated as them — and the _operator table_ registers `KindMul` and
  `KindDiv` notation over those laws, so `m * v` elaborates at the momentum kind and a pair
  with no entry has no product. Functions go through the
  {ref "function-calculus"}[function calculus], six families sorted by kind signature. What
  is checked is explicitness and propagation, not truth: an edge is an authored claim,
  enumerable like an axiom ({ref "trust-model"}[the trust model]).
- *Dimension certifies; it does not decide.* $`\dim : \mathrm{Kind} \to \mathrm{Dimension}`
  is a {ref "dimension"}[forgetful functor]: every edge the algebra admits is proved
  dimensionally coherent, and agreeing dimensions are necessary, never sufficient. A unit is
  a distinguished quantity of one kind, converted by proved round trips and never across
  kinds ({ref "units"}[Units and the dimension-1 problem]); the units the base/derived split
  does not fit get a category of their own ({ref "scale-spanning"}[Scale-spanning units]).
- *Aggregation is a claim about the kind.* Which kinds sum over a carving of a system into
  parts, and under what law or tolerance, is declared and proved rather than assumed
  ({ref "extensivity"}[Extensivity]).
- *One model, several carriers.* A model is written once over a carrier typeclass and
  instantiated at `ℝ` to prove, at binary32 to bound rounding, at `Float` or a GPU tape to
  run; the kinded term erases to the bare-number kernel, so the checking is paid at compile
  time ({ref "write-once"}[Write once, correctly]). The same parametricity carries
  measurement uncertainty through the model and flags where floating point loses
  information at the scale of the input uncertainties
  ({ref "uncertainty"}[Uncertainty quantification and numerical adequacy]).
- *A module declares its boundary, what it computes, and what its quantities must
  satisfy.* A `Provenance.Contract` states a module's kind-typed ports and exits, a
  `Provenance.Relation` its measurement model as a theorem edge, and the aggregation
  classes on its outputs are what license sharding it
  ({ref "metrological-modularity"}[Metrological modularity]). A `Provenance.Requirement`
  per produced port states what that port's quantity must satisfy and by what evidence —
  provable by a theorem, or empirical by a gate against a referent the model does not
  define — surveyed and censused, with the deferred ones counted
  ({ref "requirements-as-evidence"}[every claim a model makes, with its evidence]).
- *The standard is the test.* Eleven parts of ISO/IEC 80000, item by item, with checked
  dimensions and proved defining relations ({ref "iso80000"}[The standards catalogue]);
  Dybkær's and the VIM's clauses are cross-referenced to the declarations that formalize
  them ({ref "cross-references"}[External cross-references]).
- *Annotations declare; commands ask.* The {ref "annotations-at-a-glance"}[annotations] an
  author writes and the {ref "commands-at-a-glance"}[commands] that audit them are
  catalogued in {ref "using-the-library"}[Using the library], and the
  {ref "model-template"}[model] and {ref "deployment-template"}[deployment] templates fix
  what a domain document conforming to the calculus states.

## In plain terms — the requirements
%%%
tag := "plain-terms"
%%%

In plain terms, _rigorous metrology_ here means:

- *Telling apart quantities that look identical.* Two measurements in the same
  units can still be different in nature — volumetric and gravimetric soil
  moisture are both "just a ratio", yet confusing them corrupts a result. The
  calculus keeps such quantities distinct _types_, so the mix-up is impossible
  rather than merely discouraged; agreeing units (or dimensions) are treated as
  necessary but never sufficient (R1, R7).
- *Rejecting nonsense arithmetic before it runs.* Adding a length to a mass — or
  even a torque to an energy, which share the same dimension — is a compile-time
  error, not something caught (or missed) at run time. Quantities that genuinely
  combine, such as a torque times an angle giving an energy, are sanctioned
  explicitly; everything else is refused (R4, R5).
- *Knowing which operations even make sense.* What you may do to a measurement
  depends on its scale: you can rank mineral hardness but not average it; you can
  subtract Celsius temperatures but only take ratios of thermodynamic ones. These
  rules are enforced automatically (R6).
- *A faithful hierarchy of kinds.* Width and height are special cases of length —
  usable where a length is wanted, never the reverse — while a general kind
  (length) is never confused with one individual measurement (the length of this
  pencil). A kind can even be tied to the system and component it is _dedicated_ to,
  so "water content of soil" is named in its own right, and a value carries the object
  it characterizes in its own type, so one soil column's water content cannot stand in
  for another's (R2, R3, R19, R22).
- *Units that convert safely and never silently.* A unit is a chosen reference of
  one specific kind; a conversion round-trips exactly, and there is simply no
  conversion between units of different kinds (R8, R16, R17).
- *Summing only what may be summed.* The masses of the parts add up to the mass of
  the whole; the volumes of mixed liquids do not. The calculus tracks which
  quantities aggregate and refuses to assume it of the rest (R9).
- *Classifications you can trust because they are earned.* Labeling a value "an
  area" requires a proof that it really is a width times a height; an arbitrary
  number cannot wear the label (R12).
- *The same model from proof to running code.* One quantity can carry exact real
  numbers for proving properties and IEEE floating-point for execution — with a
  theorem guaranteeing the running code matches the proven specification, rounding
  and all — and a vector quantity is a list of numbers under a _single_ shared
  unit, not a bag of separately-united components (R10, R11).
- *Components that remember the frame they were read in.* A vector quantity's numbers
  are coefficients in some chosen set of axes, and that choice is no part of the
  physics: turn the axes and every component changes, while the scalar product of two
  vectors does not. Readings taken in different frames do not combine, a change of
  frame acts on them through the law their kind of index obeys, and the combinations
  that are genuinely frame-independent are the ones proved to be (R20).
- *Honest unit classification.* The SI sorts units into _base_ and _derived_, but not
  even the seven base units are alike: the mole is dimensionally a pure number and the
  candela a power, and each stays a base unit only because it carries a human-chosen
  coefficient sized to keep everyday values readable. Units like these get a category
  of their own — _scale-spanning_ — instead of being forced into a base/derived split
  that does not fit them (R13).
- *Uncertainty propagated, with the cheap method licensed by the expensive one.* An
  input carries a spread as well as a magnitude, and the calculus carries it through
  the model by one of three methods of rising cost and fidelity: a linearization, a
  cumulant method that keeps the shape of the tails, and a sampling method that keeps
  the full non-linearity. The three are proved to nest — each coarser one is a
  projection of the finer one — so reaching for the cheap method is an approximation
  with a stated relationship to the expensive one rather than an act of faith. The
  variance that comes out then certifies a coverage interval: a conservative one that
  assumes nothing about the distribution's shape, an exact one where the shape is
  known (R14, R18).
- *Knowing when single precision is enough.* Because one model runs at exact reals and
  at floating point alike, the two can be compared where it matters. An input whose
  contribution falls below half a unit in the last place of the running sum is
  _numerically invisible_ — its uncertainty was silently dropped — and its dual is a
  subtraction that is exact yet magnifies the relative uncertainty of what remains.
  Both are flagged, so "enough precision" is a checkable property of a model at its
  inputs rather than a habit (R15).
- *Rigor that costs nothing at run time, and reads back as mathematics.* The kinded
  expression compiles to exactly the term a hand-written bare-number kernel would —
  same operations, same rounding, nothing added — so what the kinds buy is checking,
  paid at compile time and not at run time. In the other direction, a definition is
  rendered back out of its own elaborated form as a typeset equation with the kind
  bookkeeping suppressed, so what a reviewer reads is generated from what the machine
  checked, not written alongside it (R21, R25).
- *Where a number came from, and how much of a program is answered for.* A value can
  carry an auditable record of the graph that produced it — which inputs, through which
  steps, and where values left the calculus for bare numbers — against a boundary the
  author _declares_ and the machine checks against the boundary the code actually has.
  Such an audit is always a claim about one named scope, never about the library, and a
  scope once blessed may only grow: a regression fails the check instead of quietly
  passing it (R23, R24).
- *Modules that state what they compute, and what may be split.* A module's declared
  boundary carries the relations its outputs stand in to its inputs — each backed by a
  theorem the kernel checks, each numerical bound naming a kinded tolerance. The same
  declaration says which outputs aggregate over a carving of the data, and that is what
  licenses running the computation in tiles or shards: a theorem says the total is
  preserved, rather than the schedule being trusted to preserve it (R26, R27).
- *What a module's quantities must satisfy, and by what evidence.* A requirement is stated
  beside the boundary it governs, in the author's words, with its evidence: a theorem,
  where the statement closes over the model, spot-checked where the model runs; or a gate
  against a named referent the model does not define — a datasheet value, a prior, a
  reference measurement — where it does not. Which of the two it is, the machine reads off
  the statement rather than taking the author's word, and every output either carries a
  requirement or says why it needs none (R28).

Between them these bullets name all twenty-eight requirements, each of which is stated
precisely below; the status table at the end of that section maps every requirement to
the checked declarations that address it.

## What an author writes, and what the machine checks
%%%
tag := "author-obligations"
%%%

The {ref "using-the-library"}[Using the library] chapter explains each annotation in turn.
This section is the summary to have before reading it: what a model written in the calculus
asks of its author, and what the author gets back. Since the kind propagates in the type
({ref "paradigm"}[the paradigm]), an author states three things, and the machine checks
all three.

*First, the equations are written over kinded variables.* Where a physics text writes
$`T = \tfrac{1}{2} m v^2` over bare reals, the model writes it over a `Quantity massK ℝ`
and a `Quantity velocityK ℝ`, and every operation between them has to be licensed:

- Addition and comparison are gated by the kind index itself. Two quantities of the same
  kind add; a velocity added to an angular velocity is a type error (R4).
- Products and quotients go through the _operator table_. A `KindMul k₁ k₂ k` or
  `KindDiv k₁ k₂ k` entry is registered per sanctioned pair of kinds, each wrapping the
  `ProductKind` or `QuotientKind` law the ISO 80000 defining relations are stated as: the
  entry `KindMul massK velocityK momentumK` encodes ISO 80000-4 item 4-8, $`p = m\,v`. A
  file opts in with `open scoped PropertyKindCalculus.OperatorTable`, after which `m * v`
  elaborates at the momentum kind. Where no entry exists, the product does not elaborate
  at all (R5, the {ref "interaction-algebra"}[interaction algebra]).
- Functions go through the _function table_ (the {ref "function-calculus"}[function
  calculus]), which sorts them into six families by kind signature: kind-preserving
  (`abs`, `min`, `max`), powers and roots, the dimensionless transcendentals, the
  trigonometric functions, logarithmic levels, and re-expression against another reference.
  The trigonometric family is the showcase: a plane angle is dimension one but a distinct
  kind, so `sin` of an angle is fine while `sin` of a reflectivity is a category error a
  dimension-only system cannot forbid.

What the switch buys is the two things a bare equation cannot say. A kinded expression
combines only where the algebra licenses it. And the kind separates what the dimension
cannot: the ForPhysLib classical-mechanics benchmark alone has six distinct kinds at the
joule (kinetic, potential, mechanical, the Lagrangian, and König's translational and
rotational pair), two at $`\mathrm{T^{-1}}` (angular frequency and angular velocity, the
same letter $`\omega` in two subtrees), and two at $`\mathrm{T}` (duration and period),
and the distinctions are decidable (`angularFrequency_ne_angularVelocity` is closed
`by decide`). The kinds are paid for at compile time, not at run time (R21): the kinetic
energy authored through the table, $`\tfrac{1}{2}\langle p, v\rangle` built from the
edges $`m \cdot v \to p` and $`p \cdot v \to 2T`, erases to PhysLib's
$`\tfrac{1}{2} m \langle \dot{x}, \dot{x}\rangle` by the theorem
`kineticFromTableQ_erases`.

*Second, the boundary is declared.* Each source, sink and hand-granted crossing of the
{ref "paradigm"}[paradigm] carries its annotation from the
{ref "boundary-family"}[boundary family]. Inside such a declaration, where no check applies,
the mint itself is written as an _attestation_:

```
@[inline, expose] def attest (_why : String) (m : R) : Quantity k R := ⟨m⟩
```

It is definitionally the raw value: the physics context is in the type, `Quantity
velocityK ℝ` say, not in the string. What the string does is put the judgment on the
record. The boundary audit harvests it and prints it beside the site, so each authored
mint is a one-line review artifact rather than an anonymous `⟨m⟩`. The discipline is that
`attest` is the last resort, for a classification with no machine-checkable evidence,
and the reason should say why no check applies; where a `KindAdmissible` check exists,
`Quantity.certify` runs it and keeps the receipt in the type.

One command enumerates all of it: `#kind_boundary_audit ForPhysLib.ClassicalMechanics`, the
{ref "boundary-family"}[boundary audit], prints one line per boundary site in that
namespace — its tier and, for an attestation, its harvested reason — and ends
`42 boundary site(s), all tagged — clean`. The report is pinned with
[`#guard_msgs`](https://lean-lang.org/doc/reference/latest/Interacting-with-Lean/#hash-guard_msgs),
so an entry point nobody declared fails the build. That is not a type error, to be clear: a
raw `⟨x⟩` typechecks. The audit is what refuses it (R23, R24).

*Third, the requirements are stated.* What a module's quantities must satisfy — a bound,
a band, a tolerance — is a `Provenance.Requirement` beside the boundary that produces
them, and it says by what evidence it is met. A provable requirement's statement closes
over the model, so a theorem discharges it, with `Bool` spot checks the command evaluates
where the model runs; an empirical requirement names a referent the model does not define
— a datasheet value, a prior, a reference measurement, marked
`@[kindReferent "where it comes from"]` — so a gate against that referent discharges it,
or an attestation with its reason defers it. The category is read off the statement's
constants, not chosen: a witness that names a referent is refused as provable, and a gate
that names none is refused as empirical. `#kind_requirements` surveys a namespace's
requirements as one pinned report, and `#kind_requirement_coverage` asks of every produced
port whether a boundary/port-matching requirement governs it. For object scopes, the result
member's type supplies the inferred object domain; a missing index or unresolved bearer is
an unchecked violation unless the boundary is exempted. A `.sort` scope requires an indexed
result and a `Sorted` instance; the census first reduces the actual result bearer's sort
inside the member telescope. A definite match governs, a definite mismatch falls back to
object scopes or is ungoverned, and a stuck sort follows the object-domain path and may be
unchecked. `.decided` governs only when its `deciderProof` proves the decider holds for
every result of the member; otherwise the census marks it unchecked. `.all` remains broad
({ref "requirements-as-evidence"}[every claim a model makes, with its evidence]).

# Requirements

What follows is the fixed set of requirements PropertyKindCalculus is *specified*
to meet. The next section, *Why a calculus, not a taxonomy*, argues *why* a
calculus is needed where a taxonomy stops, and the chapters after it develop and
prove each requirement; this section states them up front, as the axes the design
is judged against, with a status table at the end mapping each axis to the
declaration that discharges it.

The twenty-eight requirements, R1–R28, fall into nine groups — the section
headings of the generated traceability matrix at the end of this section:
- how kinds are *structured*, and how quantities characterize objects and named
  parts of named systems (R1–R3, R19, R22);
- how *operations* on kinds are gated (R4–R6);
- how the kind layer is kept *consistent* with the coarser dimension and unit
  layers (R7, R8, R16, R17);
- how values *aggregate* over parts (R9);
- how values are *represented* — the numeric carrier, vectors under one scalar
  unit, frames and variance (R10, R11, R20);
- how *classifications* are certified, of kinds and of units (R12, R13);
- how *uncertainty* is propagated, judged numerically adequate, and covered by
  intervals (R14, R15, R18);
- what the discipline *costs the author* — erasure and rendering (R21, R25); and
- what *evidence* a value and a module carry — provenance, audit, the checked
  measurement model, licensed distribution, and the requirements stated on its
  quantities (R23–R28).

Below, a group whose axes are best read separately takes one heading per axis.
R21–R25 entered the catalogue from the ForPhysLib benchmark's design-neutral MR
requirements; the trace between the two numberings runs in both directions in the
*Requirement validation* subsection at the end of this section.

## Kind structure (R1, R2, R3, R19, R22)

*R1 — Kinds are first-class and discriminate within a dimension.* Two properties
of the same physical dimension can still be different kinds, and the type system
must keep them apart. Volumetric water content (`Quantity vwc`), gravimetric
water content (`Quantity gwc`), relative permittivity, reflectivity, and
emissivity are all dimension-one, yet `Quantity vwc` and `Quantity gwc` must be
*different types* — not interchangeable values. (QUDT's and SysML v2's `QuantityKind` is subsumed here as one such kind —
a scale-gated leaf — not as the root.) This reaches its limit on ISO 80000-11
_Characteristic numbers_, where *all 115* kinds — every one a dimensionless ratio — share
dimension one, so the dimension functor collapses the entire part to a single point and
only the kind layer holds its members apart (see the {ref "iso80000-part11"}[ISO 80000-11 chapter]). The
*principled* form of this within-dimension discrimination — naming a kind by the
system and component it is _dedicated to_, so volumetric and gravimetric water
content differ by their kind-of-property rather than by an identity string — is
Dybkær's dedicated kind-of-property (see the {ref "dedicated-kind"}[Dedicated kinds-of-property chapter]).

*R2 — Specialization is a lattice, with comparability but not identity.* Width,
Height, and Diameter each specialize Length, and a kind may specialize several
parents at once — a lattice, not a tree. Specialization is a preorder (reflexive
and transitive) and induces a *one-way* coercion: a `Quantity Width` may be used
where a `Quantity Length` is wanted, never the reverse, and that up-cast is a
visible, deliberate loss of information — realized as `Quantity.widen`, the lift along a
proved `Specializes`, with the sum and the comparison of comparable kinds licensed *at
the join* (`SpecializationLift`). Width and Height remain *mutually
comparable* — they share the super-kind Length — while staying distinct kinds. This
requirement is now realized on the real standard: the ISO 80000-3 length family
(width, height, distance, radius, … of items 3-1.2 … 3-1.12, all of dimension `L`)
is specified as a specialization lattice over the general length kind, each species
individuated *not by fiat but by an explicit measurement principle* (see the
{ref "iso80000-part3"}[ISO 80000-3 chapter]), and the same pattern recurs on Part 4's force family, Part 5's
thermodynamic potentials, and IEC 80000-6's AC power family — active, reactive, and
apparent power as species of one power kind, carrying three different unit strings
(`W`, `var`, `VA`) over one dimension (see the {ref "iso80000-part6"}[IEC 80000-6 chapter]) — and on ISO 80000-7's
radiation trios, where radiant, luminous, and photon flux are one measurand in three
modes, the radiant and luminous members even sharing a dimension (see the
{ref "iso80000-part7"}[ISO 80000-7 chapter]). ISO 80000-11 pushes this furthest: the same name recurs as a
_different kind_ across its transport-phenomena clauses — the two Froude numbers, the five
Stokes numbers, the four Bejan numbers — each sub-suffixed sibling sharing *both* name and
dimension (one) with the others, so the measurement principle alone tells them apart (see
the {ref "iso80000-part11"}[ISO 80000-11 chapter]).

*R3 — General versus individual is type versus term.* A kind is the general
notion (a *type*); a particular measured value is an individual (a *term* of that
type). `Length` is a type; the length of this pencil is a term of type
`Quantity Length`. The two are never conflated — the punning OWL permits between a
class and its instances is structurally impossible here.

*R19 — A quantity characterizes an object; object identity is carried in the type.*
R3 separates the general from the individual; R19 says *whose* individual. A measured
value characterizes some object — this pencil, oscillator A — and that object rides in
the type (`IndividualQuantity o k R`), so two same-kind quantities of different objects
are different types and `ω_A · x_B` is a compile-time error, not a naming convention.
Same kind, different object; the object axis is independent of the kind axis, which is
exactly what dissolves the tagging dilemma (a dimension tag can make masses
distinguishable *or* addable, never both — the object index makes them both). The object
is drawn from an *arbitrary type*, not from the nominal system carrier alone, so a host
library's own objects — the particles of a mechanical system, the cells of a mesh — are
admissible indices without that library changing; see the {ref "object-types"}[object type chapter] for
what that costs and what it does not buy.

*R22 — A quantity is dedicated to a named component of a named sort of system;
dedications of distinct sorts are provably distinct, and the particular is the object
index's.* The sharpened successor of the part of R19 that "object identity" undersold,
minted from the ForPhysLib benchmark's two-rover construction (see *Requirement
validation* below): with one system there is no way to distinguish "the sum of the
parts" from "the sum of some masses of the right dimension", because every mass in
scope is a correct summand. `DedicatedKind` records the `System — Component ; kind`
triple with the `System` slot naming the sort — one catalogue entry for the fleet
(`distinct_of_sort`, `dedicatedFor_congr`) — and the object index is what makes
cross-system substitution — rover 1's total mass drawing on rover 2's wheel — a type
error rather than a modeling discipline.

## Operation gating (R4, R5, R6)

*R4 — Operations are gated by kind (the additive law).* Arithmetic that keeps a
quantity within its kind is well-typed; arithmetic across incompatible kinds is a
*compile-time type error*, not a runtime check. `Width + Width = Width`
type-checks; `Width + Height` does not — and, decisively, neither does
`Torque + Energy`, even though torque and energy share a dimension. Matching
dimension is not licence to add.

*R5 — The interaction algebra is a partial, typed, ternary product.* Some kinds
combine *across* kinds to yield a third: torque times plane angle is energy,
force times length is work. The combination is partial and curated — most pairs
combine to *nothing* (fuel-consumption times rainfall is a category error, not a
number) — and it carries a division dual, with multiplication and division proved
inverse. This multiplicative combination is distinct from R4's additive,
same-kind gate.

*R6 — Operator availability is gated by the measurement scale, monotonically.*
Which operations even *exist* between two properties is fixed by their scale type,
$`\mathrm{nominal} \sqsubset \mathrm{ordinal} \sqsubset \mathrm{interval}
\sqsubset \mathrm{ratio}`: a nominal property admits only $`=`, a ratio property
admits $`\times` and $`\div`, and a richer scale licenses every operation a
poorer one does. This gate is *orthogonal* to kind — kind says *which* properties
may combine, scale says *which operators* are defined at all. This requirement is
now realized on the real standard: ISO 80000-5 lists thermodynamic temperature
(ratio-scale) and Celsius temperature (interval-scale) at the *same* dimension `Θ`,
so a ratio of Celsius temperatures is undefined where a ratio of thermodynamic
temperatures is not — the scale type, not the dimension, separates them (see the
{ref "iso80000-part5"}[ISO 80000-5 chapter]). IEC 80000-6 repeats the pattern on electromagnetism: electric
potential is gauge-dependent (fixed only up to an additive reference), hence
interval-scale, while electric potential difference, of the same dimension `V`, is
ratio-scale (see the {ref "iso80000-part6"}[IEC 80000-6 chapter]).

## Soundness bridges (R7, R8, R16, R17)

*R7 — Dimension certifies coherence; it does not decide legality.* Every kind has
a dimension, but dimension is a *consistency check*, not the authorization:
matching dimensions are necessary yet never sufficient — which is exactly what
lets R4 reject `Torque + Energy`. Formally the dimension map
$`\dim : \mathrm{Kind} \to \mathrm{Dimension}` is a *forgetful functor* and a
*homomorphism*:
$$`\mathrm{KMul}\ k_1\ k_2\ k_3 \;\Longrightarrow\; \dim k_3 = \dim k_1 \cdot \dim k_2.`

In plain engineering terms: $`\dim` is a deliberately *lossy, one-way*
translation from the rich kind layer down to the coarse SI-dimension layer. It
keeps only the base-quantity exponents (length, mass, time, …) and *forgets*
everything else, so many distinct kinds collapse onto the same dimension and
there is no way back — that is what "forgetful" names. Calling it a
*homomorphism* says the translation *respects multiplication*: the dimension of a
product equals the product of the dimensions (the exponents add), so the kind
layer and the dimension layer can never disagree about what multiplying means. It
is the discipline of ordinary dimensional analysis, stated and proved as a law
rather than performed by hand.

*R8 — Units are chosen values of a kind; conversion is a faithful round-trip.* A
unit is a distinguished value of a kind (a metre is a chosen length), and a
measured quantity is a number times a unit. Converting a quantity from one unit
to another of the *same* kind and back is the identity — conversion is
multiplication by a ratio, defined only within a kind. There is no conversion
between units of *different* kinds; that too is a type error, not a runtime check.

*R16 — Unit references are faithful.* R8 states the capability; R16 and R17 are its
proof obligations, split so each can be discharged exactly. R16 covers the *reference*
side: commensurability of unit references is an equivalence relation, and the VIM's
number-and-reference form of a quantity value round-trips — decompose a value into its
number and its unit reference and recompose, and nothing is lost. Faithfulness here is
what makes a recorded measurement citable: the reference is part of the value's
identity, not a display convention.

*R17 — Unit conversion between commensurable units is a faithful round-trip.* The
*conversion* side of R8's claim, made exact: converting between commensurable units is
multiplication by an exact, reciprocal power-of-radix factor — SI decimal or IEC
binary — so converting there and back is the identity *on the nose*, not up to
floating-point error. The exactness is the point: a conversion factor that is a
power of the radix commutes with the carrier's rounding, which is what lets the
round-trip law hold at `Float` and not only at $`\mathbb{R}`. R20's frame
functoriality (`toFrameVector_self`, `toFrameVector_comp`) is this requirement's frame
twin: what R17 proves for the unit axis, R20 proves for the frame axis.

## Aggregation (R9)

*R9 — Extensive quantities aggregate additively over parts; intensive ones do
not.* For an *extensive* kind the value over a whole is the sum of the values
over its disjoint parts — the mass of an assembly is the sum of its parts'
masses. Where this fails it must *not* be assumed: volume on mixing is
sub-additive (ethanol and water), and that negation is stated to keep the
extensive predicate honest. Tracking which kinds are extensive is the
precondition for soundly summing measurements.

Beside the sum and the shared constant sits a third mode that is neither: the
weighted mean. It is the first aggregation that *divides*, so it is the first
that carries a side condition — the total weight is not zero — and the first
whose law does not survive the descent to an executable carrier. The mode is
carried at any `Carrier`, its law is proved where cancellation is available, and
its rung at genuine binary32 is a bound rather than an equation. Those three
sentences are one structure read at three carriers, not three structures.

## Representation parametricity (R10)
%%%
tag := "representation-parametricity"
%%%

*R10 — A quantity value is parametric in its numeric representation type.* The
magnitude of a scalar quantity is carried at a *representation type* $`R`, a type
parameter bounded by whatever algebraic structure a given task demands, so the
*same* kind-indexed value can be instantiated at whichever $`R` the task needs —
without changing the kind, scale, dimension, interaction, or extensivity layers
above it. This is the axis dependent types make not just possible but *necessary*:
the carrier the kind sits over is exactly where proof and execution diverge, and a
single quantity must serve both. Three *real* representations matter, and they are not
interchangeable — and a fourth *complexifies* any of them:

- *Lean's $`\mathbb{R}` — for proofs.* A complete ordered field: the continuous
  specification against which laws (monotonicity, conversion round-trips,
  extensivity) are stated and proved.
- *A finite floating-point rounding model — for numerical-accuracy reasoning.*
  TorchLean's `FP32` (FloatLib's `NF` at the binary32 grid: round-to-nearest,
  ties-to-even over $`\mathbb{R}`, finite-only, with `toReal : FP32 → ℝ`). It is
  *non-computable* — it exists to bound rounding error against the $`\mathbb{R}`
  spec, not to run.
- *An executable IEEE-754 type — for exact-execution reasoning and code
  generation.* `IEEE32Exec`, this work's name for FloatLib's `ExecFloat.Binary 8 23` (a bit-level binary32 word), which
  models NaN, infinities, signed zeros, and subnormals, with `toFloat`/`ofFloat`
  and `isNaN`. This is the representation that actually runs and the one in which
  exceptional values (NaN) can be reasoned about — what one might call the
  "exec" float, distinct from the `FP32` rounding *spec*.
- *The complexification $`\mathrm{Complex}\ R` of any of the above — for
  complex-valued quantities.* Many physical quantities take a complex value (the
  relative permittivity of a lossy dielectric $`\varepsilon = \varepsilon' +
  j\varepsilon''`, an impedance, an AC phasor); complex-ness is a property of the
  *carrier*, not the kind, so $`\mathrm{Quantity}\ k\ (\mathrm{Complex}\ R)` is the
  *same* kind layer over a complexified carrier. As a functor $`R \mapsto
  \mathrm{Complex}\ R` it lifts each of the three above — $`\mathrm{Complex}\
  \mathbb{R}` to prove, complex binary32 to certify rounding, $`\mathrm{Complex}\
  \mathrm{Float}` to run. It is a `Carrier` — and a `LawfulCarrier` whenever $`R`
  is, since complex addition is componentwise so the additivity laws lift for free —
  carrying the full field $`+\,-\,\times\,\div`; but it is *unordered* (there is no
  $`\le` on $`\mathbb{C}`), so unlike the real carriers it sits outside the
  ordinal/interval/ratio carrier tower: complex magnitudes are compared by modulus,
  not ranked.

Soundness *across* representations is itself a theorem, not an assumption: an
exec/spec *refinement* (the executable float result is the rounding of the real
result) lets a law proved over $`\mathbb{R}` transfer to the executable run. In
plain engineering terms: choose the number type to fit the job — reals to prove,
the rounding model to bound error, the IEEE kernel to run and to catch NaN — while
the kind, dimension, and unit machinery above is written once and is identical for
all three. This refines R1/R3/R4's kind-indexed value into a doubly-indexed
`Quantity (k : KindOfProperty) (R : Type)` whose arithmetic is bounded by a
`Carrier` typeclass on $`R`. The value layer and its additivity laws are *realized*
(sorry-free): `Quantity k R` with same-kind addition, the additivity laws proved
once over any lawful carrier, and three carriers — `Int` and `ℝ` (lawful, for
proof) and `Float` (executable, deliberately not lawful). The exec/spec
*refinement* across representations is now *also realized* (sorry-free): the
abstract bridge `CarrierRefinement` and its kind-indexed capstone
`Quantity.add_refines` — a law over the lawful spec carrier descends to the exec
carrier as one rounding step — instantiated in the separately-built `Torch`
library at binary32: TorchLean's `FP32` (the rounding *spec*, an *unconditional*
refinement of $`\mathbb{R}`) and `IEEE32Exec` (the *executable* kernel, refining
$`\mathbb{R}` on the finite/no-overflow path, with overflow surfaced as an explicit
side condition rather than silently dropped).

The bridge spans the whole arithmetic surface, not the additive part alone: `MulRefinement`
and `DivRefinement` carry the same forgetful map and rounding to $`\times` and $`\div`, and
`Quantity.mul_refines` / `Quantity.div_refines` lift them across a *licensed kind change* —
the exec product of a `k₁` and a `k₂` quantity, viewed in the spec carrier, is the rounding
of the spec product at the product kind `k`. The rounding obligation and the kind license are
independent and compose, so a rounding step cannot launder a product the kind calculus
refuses. This is what lets a weighted mean, a ratio, or a sensitivity coefficient cross at
all — none of them is an addition. The division law is unconditional at the *specification*
rung only because $`\mathbb{R}` totalizes $`x/0`; the executable rung's
`Quantity.div_refines_exec` asks that the executable quotient be finite, which is where a
zero denominator is actually caught: a finite dividend over zero is an infinity or a NaN.

The real representations above and their complexifications, ordered from proof to
execution, are the {deftech}[carrier ladder]{index}[carrier ladder]: each representation
is a rung, and a definition written once over an abstract carrier is instantiated at
every rung by one map. *Laws transfer across the ladder; side conditions do not.* That
asymmetry is the counterpoint to everything above, and it is worth stating as a rule
rather than as a property of one theorem. The bridge carries a *law* from the lawful carrier to the
executable one at the cost of a single rounding step. It carries a *side condition* —
a hypothesis a definition holds as a field, so that the degenerate case is not a term to
be handled — not at all. The reason is visible in the statement: a condition phrased in
the carrier's own arithmetic says a different thing at each carrier, and the different
things are logically independent. A field that is one line of Lean, quantified over the
carrier, is not thereby carrier-generic; it is carrier-relative.

The weighted mean is the worked instance, because it is the first aggregation mode with a
side condition at all. A carving's license says its total weight is not the *carrier's*
zero. At binary32 that is a claim about the *rounded* fold; the bound relating the
computed mean to the exact one also needs a claim about the *exact* fold; and neither
implies the other, in either direction:

- three weights $`2^{24}`, $`1`, $`-2^{24}` sum exactly to $`1` and total exactly $`+0`
  on the grid — a mean that exists, refused;
- four weights $`2^{24}`, $`1`, $`1`, $`-(2^{24}+2)` sum exactly to $`0` and total exactly
  $`-2` on the grid — a mean that does not exist, computed, with a finite and plausible
  value and no exceptional flag anywhere to catch it.

So testing a computed denominator against zero is a guard on the number the machine formed,
not on the quantity being defined. Two arrangements put the two conditions back together,
and they rank. *Do not round the denominator*: where the refinement's rounding is the
identity — a count folded in $`\mathbb{N}`, converted once — forgetting the total *is* the
total of the forgotten weights, so there is one condition rather than two. This is the
strongest fix and it is available whenever the weights are counts or indicators, which is
the ordinary case for a validity-masked average. *Or keep the weights nonnegative*: both
failures above are built from cancellation, and ruling it out restores the equivalence for
weights that are genuinely real-valued — masses, areas, durations, coverage fractions.

The reading generalizes to every $`\mathrm{Prop}` field phrased in carrier operations. The
other instance already in the library is a real-valued unit's nonzero-magnitude license.

## Value representation: vectors and scalar units (R11)

*R11 — Units are scalar; a vector quantity is a numerical array times one scalar
unit.* Following ISO 80000-2 §18 (scalars, vectors and tensors), a vector (or
tensor) quantity is written as a *numerical* vector multiplied by a single unit,
and "all units are scalars" — *not* as a collection of per-coordinate quantity
values each carrying its own number × unit; the quantity itself is independent of
the coordinate system while its numerical components are not. This is exactly the
R10 carrier taken at a numerical-array type: a vector quantity is
`Quantity (k : KindOfProperty) (Fin n → R)` — one kind $`k`, the numbers an
$`n`-vector in the carrier $`R`, and one *scalar* `MetrologicalUnit` of the kind
for the whole vector — and the additivity laws transfer to the vector carrier by
the *same* parametric proof used for scalars (the pointwise `Carrier (Fin n → R)`).
It is the ISO 80000-2 §18 *numerical-array* reading of value representation, and it
aligns with the VIM's "a quantity is scalar; a vector/tensor is a composite of
scalar quantities" — the priority SysML v2 inverts (see *Why a calculus, not a
taxonomy*). The *structural* apparatus is a separate axis, specified as R20 below.

One consequence of the numerical-array reading needs stating here because it is a
gate rather than a capability. A carrier supplying `Mul` is not thereby supplying
*the* multiplication of magnitudes: Lean's `Mul (Fin n → R)` is pointwise, so the
componentwise product of two position vectors would elaborate through `Quantity.mul`
as a correctly kinded, correctly dimensioned area that is no physical quantity at
all. `ScalarCarrier` is the carrier-side gate that refuses it — the missing half of
the doctrine `QuantityClassification` already stated, that a kind's scale says an
operation is *meaningful* while a carrier's tier says the representation can
*compute* it. It is a marker class, and deliberately so: the same $`\iota \to R` is a
scalar carrier when its indices are independent *samples* (the batch carriers) and
not when they are *components*, and no property of the type decides which. The
operations §18 does license on a vector quantity — the scalar and vector products —
are not pointwise and belong to R20.

## Value representation in the structural sense: frames and variance (R20)

*R20 — Components carry the frame they were read in and the variance they transform
with; a scalar product is invariant under an orthonormal change of frame and a
component is not.* R11 above specifies the numerical half of ISO 80000-2 §18 and is
silent on the sentence the standard puts next to it: the quantity is independent of
the choice of coordinate system while its numerical components are not. Independence
of a choice is not a property an array has — it is a property of how the array
behaves when the choice changes — so `Quantity k (Fin n → R)` does not record that a
choice was made at all.

What a frame, a rotation between two frames and a quaternion mean is stated outside
Lean, in `requirements/naif/` of the repository: three terminology dictionaries built
from the documents of JPL's Navigation and Ancillary Information Facility (NAIF), and
requirements in SBVR Structured English over their terms, each naming the NAIF passage
it restates. They are the reference for R20. The declarations described below predate
them and do not yet meet them; issue 143 of the repository tracks the redesign.

`InFrame f var k R` adds the two indices that do: the `Frame` the components were
read in, and the `Variance` (scalar, coordinate, vector, rank-2) whose transformation law they
obey. Three points make this an axis of its own rather than a second kind of unit:

  * *A frame change is dimension-blind.* A *unit* change acts through the
    dimension — the factor `UnitScale.dimScale` computes is a function of it — so the
    dimension layer supplies unit covariance unaided (R7, R17). A *frame* change acts
    through the carrier: position, velocity, force and field all turn by the same
    matrix, and their dimensions have no bearing on it. Nothing multiplicative
    reaches variance, so no refinement of the dimension basis reaches it either.
  * *The frame is an index, where the unit is not.* A kind determines a canonical
    unit and a conversion is recoverable from the dimensions; neither holds of a
    frame, and two readings of one quantity in two frames agree in kind, dimension,
    unit, object and carrier. There is nothing else left to catch the mixture.
  * *The change between two frames is computed, not supplied.* A frame name does not
    say how two frames are related, so a reading changes frame only inside a
    `FrameKernel`, which defines each frame once: as inertial, or as a fixed offset
    from another frame by one matrix. These are two of the frame classes of a SPICE
    frame kernel. `InFrame.toFrameVector` takes the frame to read in and the kernel
    computes the matrix (`FrameKernel.change`), so two callers cannot apply different
    matrices between the same two frames. The kernel is part of the type of its
    frames: readings in frames of two kernels do not add, whatever the frames are
    called.
  * *The kernel's changes are coherent.* For an orthonormal kernel every change is
    orthonormal (`change_isOrthonormal`), every path between two frames is the same
    change (`change_comp`), and along a definition the change is the defined matrix
    (`change_fixedOffset`).
  * *What survives is a theorem.* `dot_toFrameVector` proves the scalar product the
    same in every frame of an orthonormal kernel, and `component_not_invariant`
    exhibits a component that differs — stated with a witness so the first result
    cannot be over-read. A component is one number and is not a scalar: its variance
    is `coordinate`, and `toFrameScalar`, which carries a scalar to another frame
    unchanged, does not accept it. Together with the functoriality of the action
    (`toFrameVector_self`, `toFrameVector_comp`) these are the frame twin of R17's
    unit round-trip.

The definitions are carrier-parametric and Mathlib-free, so a change of frame runs
at `Float` and specifies at $`\mathbb{R}`. The laws are proved once, over an arbitrary
commutative ring, in `FrameLaws`; `FrameReal` is their specialization at $`\mathbb{R}`,
the same split `Quantity`/`QuantityReal` already uses. `Float` is not a ring, so none of
them is a statement about `Float`: there a change of frame runs, and agrees with the
laws only to rounding.

### A worked example: an orbit read in two frames

How far does the frame index go when the computation is optimized or run in parallel?
The module `PropertyKindCalculus.DimensionExamples.OrbitFrames` answers on the figure
every orbital-mechanics text draws, {figref "orbit-frames"}[]: one state of a body,
read in the frame of its orbit plane and in the reference frame. The change between
them is three turns, by the argument of periapsis $`\omega` about the orbit normal, by
the inclination $`i` about the line of nodes, and by the longitude of the ascending
node $`\Omega` about $`Z`. Each orbit has its own frame kernel (`orbitKernel`): the
reference frame is inertial and each of the other three frames is defined one turn
from the next. The orbital elements are part of the kernel, so the orbit plane's
frames of two orbits are different types.

:::svg_figure "orbit-frames" PropertyKindCalculusBlueprint.Figures.orbitFrames
An orbit read in the reference frame and in the frame of its orbit plane.

Black is the reference frame $`X, Y, Z`; red is the orbit plane's frame, $`P` to
periapsis and $`W` along the orbit normal. Every red point is given by its components
in the orbit plane's frame and placed by `FrameChange.thirdFirstThird` at `Float`, the
matrix `toReference_eq` proves equal to the change of frame the kernel computes; the
angles are chosen for legibility.
:::

Each answer is a checked fact of that module:

  * *The frame cannot be taken from a row.* It is an index of the type of a reading,
    so a subset of a trajectory keeps its frame whichever rows are dropped
    (`subset_keeps_frame`), and a reading in the orbit plane's frame does not add to a
    reading in the reference frame: the sum does not elaborate.
  * *Fusing the turns is licensed.* Reading in the reference frame at once gives the
    reading the three staged turns give (`fused_eq_staged`), and the kernel's change
    is the one matrix an optimizer would build (`toReference_eq`). It is orthonormal
    (`toReference_isOrthonormal`), from $`\cos^2 + \sin^2 = 1` for each angle and
    nothing else, and reading back returns the reading in both orders
    (`there_and_back`, `back_and_there`).
  * *What is invariant, and what is not.* The squared radius and the squared speed are
    the same number in both frames (`radiusSq_invariant`, `speedSq_invariant`). A
    component is not (`height_moves`): on a polar orbit, the body a quarter turn past
    periapsis has third component 0 in the orbit plane's frame and 1 in the reference
    frame. The squared radius is carried to the reference frame as a scalar; the
    perifocal height, a coordinate, is refused.
  * *Sharding is licensed for a linear reduction, in one frame.* A sum of velocity
    increments cut anywhere, reduced per shard and then changed of frame, is the sum of
    the increments changed of frame one by one (`resultant_append`,
    `toFrameVector_resultant`). Shards read in different frames do not concatenate.
  * *Workers configured with different elements do not pool.* Two polar orbits whose
    nodes are a quarter turn apart take $`v = (1, 0, 0)` to $`(1, 0, 0)` and to
    $`(0, 1, 0)`. The allocations $`(2v, v)` and $`(v, 2v)` pool to the same
    $`(3, 0, 0)` and have the reference resultants $`(2, 1, 0)` and $`(1, 2, 0)`
    (`allocations_differ`), so no function of the pooled sum gives the resultant
    (`no_pooled_recovery`). In general $`A x + B y` is a function of $`x + y` exactly
    when $`A = B` (`pooled_recovery_iff`). The types refuse the pooling: each worker's
    readings are in a frame of its own kernel, and the two do not add or concatenate.
  * *Between two programs the frame travels in a record.* A type does not survive
    being written to a file, so readings leave as a `FrameRecord`: the rows, with the
    configuration of the kernel, the frame, the variance and the kind taken from the
    type (`exportRows`, `subset_keeps_frame`). `FrameRecord.read` returns readings only
    if the record agrees with what the reader declares (`read_isSome_iff`). A worker
    reads back its own record (`read_own`), the second worker cannot read the first
    worker's record as its own perifocal readings (`read_other_refused`), and a
    perifocal record cannot be read as reference readings (`read_other_frame_refused`).
    A configuration here is the three angles given by rational cosines and sines, so
    two can be compared by a program.
  * *Provenance carries the frame when its label does.* With labels that pair a kind
    and a frame, the hypergraph that derives the reference position by the change of
    frame is well formed, and the one that wires a position in the orbit plane's frame
    to a reference position is refused.

The limits are those of the model. The theorems are at $`\mathbb{R}`; at `Float` the
fused matrix and the staged turns agree only to rounding, which is a question for the
uncertainty layer. A `FrameRecord.read` is the checked way in and not yet the only
one: a reading can still be built from raw components with any frame declared, and the
boundary audit does not report that for frames as it does for kinds; and a record not
written by `FrameRecord.write` states what its author put in it. A kernel
defines inertial and fixed-offset frames only: a frame that rotates with time (the
PCK, CK, dynamic and switch classes of SPICE) or whose origin moves is outside it, and
a kernel is written in Lean, not read from a frame-kernel file. Two kernels are
different types unless they are the same term, so within one program pooling needs
the two workers' kernels to be the same term or proved equal; between programs the
comparison is of configurations, not of real matrices. The label pairing a kind with a frame is authored by the example; the
hypergraph's checker knows nothing about frames.

*Scope, stated as scope.* The transformations are linear changes of *Cartesian*
frame, and under an orthonormal change the covariant and contravariant laws coincide
($`C^{-1} = C^{\top}`), so one `vector` variance suffices. `IsOrthonormal` is a
hypothesis on the theorems that need it and never a field of `FrameChange` or of a kernel, so a
general linear change remains expressible while the results state their price. Still
owed, and named here rather than assumed away: the covariant/contravariant split for
non-orthogonal changes, curvilinear coordinates, bound-versus-free vectors, and
affine frames — an origin as well as a basis, which positions need and velocities do
not.

## Verified classification: kind-laws that instantiate at the quantity level (R12)

*R12 — A classification is a certificate, not an assertion; kind-laws instantiate at
the quantity level.* By default a kind is a *tag*: `Quantity k R` records the kind but
the magnitude is arbitrary, so a value can be labelled with a kind it has not earned.
R12 upgrades a classification to a *certificate* — a proof that a quantity satisfies
its kind's *defining relation* (the formalized ISO 80000 *Remark*) to quantities of the
kinds it is built from. A length built as speed × time is certified by construction; a
bare `⟨999⟩` cannot be certified against those factors. The kind becomes a *refinement*
(a tag plus its earned proof).

The reason this strengthens the calculus is *instantiation*. Every kind-law is stated
as a carrier-parametric universal over quantities with the kind-relation as a premise,
so it instantiates to a quantity-level fact by ordinary application — the inter-kind
generalization of R10's carrier-parametric laws — and any property of a kind's defining
relation transports to *every* quantity certified under it (every certified surface
area is `≥ 0`, because the area element is). The pattern comes in three algebraic
shapes — *product* (area = length · length, energy = force · length), *quotient*
(speed = length / duration, plane angle = arc / radius), and *reciprocal* (frequency =
1 / period, curvature = 1 / radius) — each a kind-law family in the core; analysis-shaped
relations such as area as a surface integral `∬ √g du dv` follow the same discipline in
the layer where their mathematics lives. These are exercised directly on ISO 80000-3's
own *Remarks* (see the {ref "iso80000-part3"}[ISO 80000-3 chapter]), where, for instance, the plane angle is
*computed* to be dimension one because it is a ratio of two lengths. R12 unifies the two
halves of the standards work: the formalized remark *is* the defining relation, and
classification is the witnessed instantiation of it.

## Unit classification (R13)

*R13 — Unit classification needs a third category beyond base and derived:
scale-spanning units.* The SI sorts units into *base* (kilogram, metre, second, ampere,
kelvin, candela, mole) and *derived* (everything built from them). Finkelstein and
Whitehead (_Eur. J. Phys._ 46 (2025) 035701) argue this dichotomy is insufficient: of
the seven base units only four — the kilogram, metre, second, and ampere — are genuinely
*dimensionally independent*, while the kelvin (the dimension of energy, via the Boltzmann
constant), the candela (the dimension of power, via the luminous efficacy), and the mole
(a dimensionless number, via the Avogadro constant) are not — yet each is kept a distinct
coherent unit because it carries a *human-selected coefficient* sized to span vast scales.
They are *scale-spanning units*, a third category. R13 specifies that category, and its
point is the unit-layer twin of R1: *whether a unit is scale-spanning is not a function of
its dimension alone*. The dimension layer can detect that the candela and the mole are
*mechanically reducible* (to power and to one), but it cannot detect the kelvin — this
work keeps thermodynamic temperature an independent dimension (ISO 80000-5 needs it), so
the kelvin's scale-spanning character is visible only through its coefficient, never
through dimensional analysis. The ampere, by contrast, *is* dimensionally independent (it
carries the electromagnetic generator), a genuine base unit — so the third category is
non-empty and distinct from the first. In plain engineering terms: just as a *kind* carries
more than its dimension, a *unit's category* carries more than its dimension; the candela
and mole (ISO 80000-7) and the kelvin (ISO 80000-5) are where this lands on the standard,
the ampere (IEC 80000-6) the base-unit foil. The category's *nonlinear* extreme is the
level — the decibel of ISO 80000-8 and of EM practice (dBm, field levels) — and it is now
construction rather than aspiration: `LevelKind` presents a ratio root kind through a
logarithmic chart against a *named reference*, with the reference and the ISO 80000-1
power/root-power role carried as kind identity (dBm and dBW are distinct kinds), the
level kind ordinal-as-a-kind so the certified addition is unprovable at it (`L₁ + L₂`,
the classic domain error, is a type error), differences landing in a provably
reference-free *gain* kind that composes by ordinary certified addition, and the
role-independent energetic combination as the licensed way two sources meet. The kelvin
is the linear member of R13's category; the decibel is its chart-bearing one, and it
lives beside the kind — deliberately not in a unit system of pure rescalings, which
cannot express even the affine °C, let alone a logarithm with a reference.

## Uncertainty and numerical adequacy (R14, R15, R18)

*R14 — Output uncertainty is computed by a provably nested ladder of methods.* A measured input
quantity carries not just a magnitude but a *dispersion*; given the uncertainty of the inputs of a
model $`Y = f(X_1,\dots,X_k)`, the calculus computes the uncertainty of $`Y`. The dispersion is an
*additive* descriptor placed alongside a quantity — moments and cumulants, an inverse-CDF sampler,
and a support range — never a change to the carrier tower, the same discipline R11 used for
vectors. Three methods estimate the output uncertainty at increasing fidelity and cost: GUM
linearization (combine variances), Willink's cumulants method (combine the second *and* fourth
cumulants, recovering the tail shape), and the derivative-free SSPRC sampling method (propagate
each input separately and combine by convolution, capturing full non-linearity). The organizing
claim is that these form a *provably nested ladder* $`\mathrm{GUM} \subset \mathrm{Willink} \subset
\mathrm{SSPRC}`: each coarser method is a projection of the finer one, all resting on the
additivity of cumulants under independent summation. The linearized methods' sensitivity
coefficients $`c_i = \partial f/\partial X_i` are *not* hand-supplied — they come from instantiating
the write-once model at an autograd carrier, R10's representation parametricity put to a new use.
This requirement is realized through Stages 1–2: the reference Monte Carlo propagator, the GUM and
Willink combines (reproducing both source papers' headline numbers as checked facts), the autograd
coefficients, the derivative-free SSPRC pipeline (recovering the fictive model's full non-linear
output uncertainty at ~67× fewer model evaluations than Monte Carlo), and all five ladder theorems —
cumulant additivity (T1), $`\mathrm{gum} = \mathrm{willink}|_{\kappa_4 = 0}` (T2), convolution adds
cumulants (T5), Willink as the $`(\kappa_2,\kappa_4)`-projection of the linearized SSPRC (T3), and
the affine reference equalling the mean (T4) — are proved over `ℝ`. The development is the
{ref "uncertainty"}[Uncertainty quantification and numerical adequacy chapter], and the full design is recorded in the
project's `UNCERTAINTY.md`.

*R15 — A floating-point representation is numerically adequate iff it loses no information at the
scale of the input uncertainties.* R10 gives a model exact reals to prove with and IEEE floats to
run with; R15 asks the sharper question the pairing makes possible — does the floating-point
representation silently drop an input uncertainty that *matters*? "Matters" is made precise by
R14's descriptor: the scale is the input dispersion itself, which is exactly why the two areas
*share* one descriptor rather than being two features. The textbook failure becomes checkable — an
input whose contribution $`c_i\,u_i` falls below half a unit in the last place of the accumulated
sum is *numerically invisible*, a silent corruption of the uncertainty result; its dual is
exact-by-Sterbenz cancellation that nonetheless amplifies *relative* uncertainty. Because the model
is written once over `[NumCarrier α]`, the check is obtained *for free* by instantiating it at an
analysis carrier that tracks each value's magnitude and carried uncertainty and flags swamping and
harmful cancellation — sound because the swamping threshold is exactly half a ulp, proved on the
rounding grid over `ℝ` and grounded in TorchLean's binary32 `FP32` unit-in-the-last-place lemmas and
its proven interval arithmetic. This requirement is realized through Stage 3: the executable
`Adequacy` carrier (a `NumCarrier` running the swamping and cancellation checks over `Float`, with a
worked flagged/clean example pair), and the three theorems over `ℝ` — A1 absorption (a sub-½-ulp
perturbation is invisible, its converse fixing the threshold), A2 Sterbenz (near-equal subtraction is
exact, its dual amplifying relative uncertainty), and A3 verdict soundness (the flag holds *iff* the
contribution is lost — sound and complete). Stage 3.1 then lifts A3 to the whole evaluation: A3′
(`DagBound`) abstracts a write-once model as a binary32 `+`/`−` DAG and proves that the `FP32`
measurand's variation over an input box reproduces the exact `ℝ` variation up to a DAG-additive
rounding budget (composed from the per-operation `FP32` half-ulp bounds), collapsing to *equality*
when no site rounds anywhere — so rounding is the sole source of the gap. Stage 3.2 then discharges
the FLT-level Sterbenz: FloatLib's `Model.roundAt_sub_eq_of_sterbenz` lifts A2 from the
self-contained `FLX` model to the gradual-underflow format binary32 actually uses (`fexp32`), so
$`\mathrm{round}_{32}(u - v) = u - v` for near-equal representable operands is a theorem about the real
rounding operator (`round32_sterbenz_exact`), and a near-equal binary32 subtraction is lossless.
Stage 3.3 then closes the executable↔spec gap: Lean's host `Float` is binary64 (model-backed on the
pinned toolchain, but not the float32 this verdict is about, and its `log2`/`exp2` are `opaque` externs),
so the *computable* `IEEE32Exec` word (FloatLib's `ExecFloat.Binary 8 23`) gets, in `Adequacy.ExecBridge`, an
executable ULP query (`ulpExp?`, its answers proved equal to `ulp₃₂`, answering on exactly the finite fragment) and an absorption test
(TorchLean's `absorbs`, the float32 sum unchanged) that is *sound* against the specification — when it fires, the
exact real sum rounds back under `round₃₂` (`exec_verdict_sound`). So the computed adequacy verdict is
provably the specified one, the residual `Float32 ↔ IEEE32Exec` step being a FloatLib theorem over Lean's
logical model of `Float32`, for finite operands, rather than an assumption or an axiom. Stage 3.4 then wires the Axis-U significance yardstick: `analyze`
drives *both* areas from one `InputDist` descriptor — instantiating a single write-once kernel at the
autograd carrier for the sensitivities `cᵢ` and at the adequacy carrier (seeded from the same
descriptor) for the verdict — so a model is adequacy-checked at the scale `cᵢ·uᵢ` its own uncertainty
descriptor defines (the soundness inherited from the A3 verdict). What remains is extending the DAG to
`×`/`÷`, scoped in the project's `UNCERTAINTY.md`.

*R18 — The recorded variance certifies a coverage interval.* Once an output's uncertainty is a
distribution, VIM 2.36–2.38 ask for a *coverage interval* — a probability attached to an interval
about the mean. The `variance` the R14 descriptor already carries must certify one, in two tiers
graded by what is assumed about the distribution's shape: distribution-free, the interval of $`k`
standard uncertainties about the mean has coverage at least $`1 - 1/k^2` — the complement of
Chebyshev's inequality, honest but conservative ($`k = 2` gives $`\ge 75\%`, not the Gaussian
$`95\%`, which is a shape assumption); and, for a bounded family, *exact* — the centered interval of
half-width $`h` of a uniform on $`[m - \delta, m + \delta]` has coverage exactly $`h/\delta`.
Neither tier needs a *true value* — the sense in which coverage is provable while *accuracy*,
closeness to nature, is not. The development is the {ref "coverage-intervals"}[Coverage intervals section] of the
{ref "uncertainty"}[uncertainty chapter]; what a coverage factor is then *for* at a limit — the
guard band of ISO/IEC Guide 98-4, derived from a stated risk rather than chosen, and a deployed
band read as coverage or as a systematic — is the chapter's
{ref "conformity-assessment"}[Conformity assessment section], which no catalogue requirement claims.

## Ergonomics and erasure (R21, R25)

*R21 — The kind layer erases: the ceremony is pure.* The standing objection to any kind
layer is authoring cost, and the honest answer is not that the cost is zero — the
ForPhysLib benchmark scores PKC *worst* of four designs at longhand authoring — but that
the cost buys checking and nothing else: the kinded authoring computes *exactly* the
bare-carrier value, and the curated-operator form (`KindMul`/`KindDiv`, the
`OperatorTable`) elaborates to the *same term* as the longhand form
(`hmul_eq_mul`, one `rfl` that transports every certificate). So `m * (ω * ω) * (x * x)`
is character-identical to bare reals, and what remains of the cost is the per-model
operator-table setup — a price the requirement makes measurable rather than deniable.
This is the *write once correctly, go fast automatically* slogan stated as an
obligation: correctness lives in the types and is paid at compile time, and the number
that runs is the one a hand-written kernel would compute.

*R25 — A kinded definition renders back as typeset mathematics.* The reading-side twin
of R21's writing-side claim. A definition annotated {ref "annotation-pkc-math"}[`@[pkc_math]`] is lifted from its
own elaborated term into a presentation language (`MathTerm`), normalized faithfully,
and pretty-printed to a LaTeX equation in the declaration's docstring — with the kind
bookkeeping suppressed and the notation (an object index as a subscript, a
conventional symbol like $`\sigma^0`) recovered rather than lost. The rendering is
pinned with [`#guard_msgs`](https://lean-lang.org/doc/reference/latest/Interacting-with-Lean/#hash-guard_msgs), so it is a regression artifact, not a comment.

## Provenance and audit (R23, R24)

*R23 — A value's provenance is recordable and auditable.* Beyond *what kind* a
quantity is (R1) and *whose* it is (R19, R22): *where it came from*. `Provenance ν κ`
records a kind-typed value-flow graph — ports, node introductions each carrying an
evidence tier, hyperedge occurrences, and the exits where values leave the calculus
for the bare carrier — and `Contract` is the boundary an author *declares* for a
scope, checkable against the boundary the scope actually computes
(`Contract.discharges`). A membership choice can be wrong, and this is the structure
it can be wrong *about*: a changed part list changes a difference list, never passes
silently.

*R24 — An audit is a claim about its scope, never about the library.* The discipline
that keeps every other requirement's evidence honest at adoption time. The unkinded
surface of a scope is *enumerable* (`boundarySites`), reported against a tier
vocabulary that includes the interface tier — the boundary where erasing to a bare
carrier is the sanctioned design, so an audit does not score a Mathlib `fderiv` call
as a defect — and a blessed scope only grows: the ratchet ({ref "boundary-family"}[`#kind_mint_ratchet`])
compares the current ledger against the pinned one and *throws* on regression, so a
clean audit cannot silently shrink to stay clean.

## The measurement model, licensed distribution, and stated requirements (R26–R28)

*R26 — A module's behavior is a checked measurement model.* The {ref "metrological-modularity"}[metrological-modularity chapter]'s
behavior clause, stated as an expressiveness requirement: a declared boundary
carries relation edges (`Provenance.Relation`) whose witnesses are kernel-checked
theorems; every relation kind has a conclusion-shape check; a `boundedBy` edge names a
kinded tolerance; named side conditions are checked against the witness statement; and
every carrier rung beyond the witness's own is answered for by a named repair or
restatement (`RelationLicense`) — a rung claimed with neither is refused. The checks are
the elaborator's ({ref "provenance-sweeps"}[`#kind_relation`], surveyed by `#kind_relations`), pinned by acceptance
and refusal probes for all four relation kinds.

*R27 — A module's distribution is licensed by declared extensivity.* The mereology
clause as a verifiable requirement: produced ports carry aggregation classes
(`Provenance.AggregationClass` — the §13.5 vocabulary of the {ref "extensivity"}[extensivity chapter],
extended by the count-keyed, parameter-conditioned, and interface-licensed classes,
each naming the tolerance, sortal, transport, or law that is the content of its
claim), and recarving or sharding a module's batch axis is licensed by theorem from
those declarations: `Recarving.distribution_license` — one map, every
declared-extensive output's total preserved — with the quasi-extensive price at most
both carvings' joins times the per-join tolerance, tied to the rounding budget where
the carrier demands it. The clause's hygiene is the elaborator's
(`checkAggregations`, rendered in every {ref "provenance-sweeps"}[`#kind_contract`] report), pinned by
acceptance and refusal probes.

*R28 — A module's requirements are stated with their evidence.* The requirement clause
of the {ref "metrological-modularity"}[metrological-modularity chapter], stated as an
expressiveness requirement: every produced port of a model boundary is governed by a
`Provenance.Requirement` or exempted with a reason (`@[kindRequirementFree]`); object
scopes are compared with the result domain inferred from the member's return type, while
missing indices or unresolved object domains are unchecked violations unless exempted;
`.sort` requires an indexed result and a `Sorted` instance; the census first reduces the
actual result bearer's sort inside the member telescope, then falls back to object scopes
or is ungoverned on a definite mismatch, while a stuck sort follows the object-domain path
and may be unchecked. A `.decided` scope requires a `deciderProof` theorem proving that its
decider holds for every result of the governed member; otherwise the port is unchecked. A provable
requirement's witness is a sorry-free theorem, or a theorem edge to a specification
boundary, whose statement names no `@[kindReferent]`-marked declaration, with `Bool` spot
checks the command evaluates where the model runs; an empirical requirement names marked
referents and a gate mentioning one, and no witness; a claimed absence is a license the
environment holds no instance of; and an attestation never stands beside a discharge. The
checks are the elaborator's (`#kind_requirement`, surveyed by `#kind_requirements`,
censused by `#kind_requirement_coverage` and gated by `#kind_requirement_clean`), pinned
by acceptance and refusal probes; what the clause buys is argued in
{ref "requirements-as-evidence"}[every claim a model makes, with its evidence].

## Requirement validation — the ForPhysLib benchmark

R21–R25 did not come from introspection; they came from *validation*, in the systems
engineering sense: not "did we build the calculus right" (verification — the
traceability matrix below) but "did we specify the right calculus". The instrument is
the ForPhysLib benchmark (`ForPhysLib/REQUIREMENTS.md`, MR1–MR32): thirty-two
requirements stated design-neutrally against concrete physics — the same harmonic
oscillator typed four honest ways, and a survey of PhysLib's twelve Markdown
`API-map.md` files, whose prose cites numbered Lean References — where each MR is scored not only for PKC but for three rival
designs and for a shipping library none of them authored. Where an MR restates an R,
that is the R *validated adversarially*: R1 asserts PKC discriminates within a
dimension; MR4 hands the same claim a physics problem that plain reals, `WithDim`, and
Buckingham-π tagging attempt first and fail structurally. The benchmark can also
*fail* PKC — it scores MR11 against it — which is what makes its confirmations
evidence rather than advertising.

The trace, in both directions:

* *Adversarial restatements* — the MR is the R given a physics test case: MR4 ↔ R1;
  MR5 ↔ R6; MR7 ↔ R19; MR8 ↔ R9; MR13 and MR27 ↔ R10; MR17 ↔ R11; MR18 and MR26 ↔
  R20; MR28 ↔ R12; MR20 ↔ R22; MR24 ↔ R23; MR30 and MR31 ↔ R24; MR11 ↔ R21;
  MR12 ↔ R25.
* *Delegated* — the MR is discharged by the layer *beneath* the kind layer, which the
  calculus consumes rather than reproves: MR1 → R7 + R4, MR2 → R5 + R7, MR3 → R17 +
  R16. This is why the benchmark's Tier 1 is the tier PhysLib's own `WithDim` wins
  outright, and it is a feature of the layering, not a gap in it.
* *A numbering trap, recorded so it stays harmless:* MR15 (exec and spec agree)
  traces to *R10* — the `CarrierRefinement` bridge and `Quantity.add_refines` —
  and *not* to R15, despite the number. R15 is the strictly sharper claim
  (adequacy relative to the *input uncertainties*, not mere rounding-step
  refinement), and no MR states it yet; it appears in the unvalidated list below.
* *Minted* — MRs whose obligations no R stated, now R21–R25: the erasure and
  operator-table purity of MR11 (R21), the rendering of MR12 (R25), the
  system-scale dedication of MR20 (R22), the provenance of MR24 (R23), and the
  audit-scope discipline of MR30/MR31 (R24).
* *Deliberately not minted* — MR23 (interface quantities naming both systems they
  join) and MR25 (genericity over the geometric dimension) have no PKC machinery to
  annotate yet, and a catalogue row with no possible annotation is exactly the drift
  the matrix exists to prevent. They are staged in `ForPhysLib/PLAN.md` and enter the
  catalogue when their first declaration does.
* *Not yet validated* — R13 (scale-spanning units), R14 (the uncertainty ladder),
  R15 (numerical adequacy), and R18 (coverage intervals) have no MR counterpart. For
  R13, R14 and R18 the benchmark's physics lacks the phenomena; R15 falls with R14,
  being defined relative to input uncertainties. That bounds what the benchmark's
  confirmation is evidence *for*, and
  `ForPhysLib/PLAN.md` stages the case studies that would reach them.
* *Validated late, in both directions* — R2 (the specialization lattice) was the near
  miss: the oscillator's `H = T + V` is a specialization family the first scoring pass
  never interrogated. MR32, appended, now does — probes in all four attempts and the
  scorecard — and validates R2's lattice while exposing what nothing above it consumed:
  `Quantity`'s addition was same-kind and no quantity-level operation took a
  `Specializes` proof, so the licensed sum at the join (`T + V` landing at the kind
  both terms provably specialize) was machinery owed — the specialization twin of
  R9's licensed aggregation. That debt is now paid: `SpecializationLift` supplies
  `Quantity.widen` (the one-way lift along a proved specialization), the sum and the
  comparison at the join, and the curated `KindJoin` table through which `T + V`
  elaborates — and the MR32 probes flipped from ⚠️ to ✅, leaving MR11 (whose residue
  `kind_algebra` has since pushed to the kind equations themselves) as the one
  requirement the calculus's own benchmark does not let it sweep.

## Out of scope (for now)

*User-specified base units* — making the dimension system parametric in the chosen base
set (so a quantity's dimensional decomposition is relative to a choice of generators,
expressing e.g. Gaussian-CGS electromagnetism, natural units, or the four-base Finkelstein
system) — was out of scope in an earlier draft and is now *delivered*. We made PhysLib's
`Dimension` itself parametric in its basis and contributed the change upstream
(`github.com/leanprover-community/physlib/issues/1441`, pull request 1447), where it has
since been *merged*; PKC consumes it from `leanprover-community/physlib` master. The
former fixed five-generator type is recovered as the default instance, so no existing
result changes. The contribution did not stop at the dimension side: the *unit* twin is
parametrized in the same basis (`UnitScale B` with its conversion-factor homomorphism
`dimScale`, which PKC's VIM4 §1.22 prefix conversion instantiates at a single generator),
and the seven-generator ISQ basis together with the embedding/projection bridge to the
five-generator one are upstream as well. The division of labour that leaves is the one this
development argues for throughout: the dimensional algebra — bases, homomorphisms between
them, unit scaling — belongs in the physics library, while the kind layer and the
catalogue's *stances* belong here. PKC then *realizes* the angle-augmented basis — PhysLib's five generators
together with *angle* — as one instantiation among several (Gaussian-CGS, natural units,
the four-base Finkelstein system, the seven-generator current-based ISQ of ISO/IEC 80000-1):
in it plane angle, solid angle, and a pure number are
dimensionally distinct (solid angle the square of plane angle, `sr = rad²`) and torque is
energy *per angle* (so `torque ≠ energy`), the very separations the five-generator group
cannot draw. The ISO 80000 catalogue stays faithful to the standard (SI convention, plane
angle dimension one) in the five-generator basis and lifts into any of these along the
injective embedding of those generators, with every kind invariant under the lift — a proved
change-of-basis theorem. Not every such lift is an embedding of generators: passing to the
current-based ISQ sends the charge generator to the *product* `I·T` (the coulomb as
ampere-second), so it is realized not by reindexing generators but as a genuine group
homomorphism, proved injective and hence lossless, and paired upstream with a projection
that retracts it (`Dimension.toISQHom`, `toISQHom_injective`, `fromISQHom_comp_toISQHom`;
consumed in `IsqBase`). The
catalogue turns this to account for *citation*: its kinds are dimensioned internally over
PhysLib's charge generator, yet the item-index dimensional formulae it prints are rendered in
the ISQ base quantity current, so a capacitance reads `M⁻¹·L⁻²·T⁴·I²` exactly as IEC 80000-6
tabulates it rather than in the internal charge encoding. The same instantiation shows the
mole/candela reduction to be a stance rather than a lack: the ISQ *offers* independent
generators for amount of substance and luminous intensity, and the catalogue declines them
(the mole stays dimension one, the candela stays power under the lift), so R13 is a modeling
choice the change of basis preserves, not an artifact of the five-generator type. Committing
the catalogue to one reformed basis would merely
privilege a single contested proposal, which is exactly what the parametricity avoids. So the controversy over which
units are base is answered on both layers: a kind is invariant under the choice of base, and
only its dimensional shadow changes. R13 captures the specific base/scale-spanning/derived
controversy over the five-generator basis.

*Value representation in the structural sense* — coordinate frames, tensor variance,
bound-versus-free vectors, and frame transformations — is a *separate, orthogonal*
axis, distinct from R10's *numeric carrier* $`R` and R11's *numerical array*. Its
principled home is an index *over* the kind, never a layer the kind hangs beneath
(the inversion the *Why a calculus, not a taxonomy* section charges against SysML
v2), and R20 above now occupies exactly that position: `InFrame f var k R` indexes a
reading by its frame and its variance, and the invariance of a scalar product under
an orthonormal change of frame is a theorem rather than a convention.

The axis is *specified for Cartesian frames*, which is less than the full
requirement. What R20 states as owed, and this section keeps owed with it: the
covariant/contravariant split for non-orthogonal changes (under an orthonormal
change the two laws coincide, which is why one `vector` variance suffices there),
curvilinear coordinates, bound-versus-free vectors, and affine frames. Naming the
remainder is what keeps the boundary honest now that the first part is discharged.

## The requirements at a glance — the traceability matrix

The requirements fall into two kinds of obligation. A *verifiable* requirement is a
truth-apt claim about the calculus — one that is either true or false of it — discharged
by a *checked theorem*: PropertyKindCalculus *proves* it. An *expressiveness*
requirement is a capability the type system must afford — general-versus-individual
(R3), units as chosen values of a kind (R8) — discharged not by a theorem but by a
*construction that typechecks*: that the witnessing declaration elaborates under CI *is*
the demonstration. Conflating the two would make a capability look like an unfinished
proof; separating them lets each be reported in its own honest vocabulary.

:::traceability_summary
:::

The matrix below is *generated* from the typed `@[requirement …]` annotations
carried by the Lean declarations (harvested by `PropertyKindCalculus.Requirements`),
not maintained by hand. It is organized by the requirement groups introduced
above; within each group, every requirement lists the declarations that
_specify_, _prove_, _implement_, or _exemplify_ it, linked to that declaration's
blueprint node. The *Status* column is likewise derived, not asserted, in the
vocabulary of each requirement's kind: a *verifiable* requirement reads _proved_
and shows links to the very theorems that discharge it; an *expressiveness*
requirement reads _demonstrated_ and links to the constructions that exhibit it;
an undischarged one reads _specified_ (addressed) or _unaddressed_.

Because every annotation attaches to a *real* declaration and every status is a
function of those annotations and the requirement's kind, the matrix cannot drift
from the source — a renamed declaration or a missing proof is a build-time fact, not
a stale cell. (This replaces the hand-maintained requirements-at-a-glance table.)

:::traceability
:::

## What _proved_ is checked to mean

A _proved_ status is stronger than "a theorem of that name compiles", and two
guarantees that `lake build` does not enforce on its own are carried by a dedicated
validation suite (`PropertyKindCalculus.Tests`, one probe per requirement group),
built by CI alongside the dimension and uncertainty layers so that _all twenty_
verifiable requirements — not only those whose theorems live in the Mathlib-free
core — are under regression on every change.

First, each verifiable requirement's theorem has its _axiom profile_ pinned with
[`#guard_msgs`](https://lean-lang.org/doc/reference/latest/Interacting-with-Lean/#hash-guard_msgs) over [`#print axioms`](https://lean-lang.org/doc/reference/latest/Interacting-with-Lean/#hash-print), so _proved_ means *sorry-free as certified by the
axiom set*, not merely that no `sorry` keyword appears: a proof relocated behind a
`sorry` raises no warning at its call sites, and only the axiom profile exposes it.
(The exportable core is largely axiom-free — most of its capstones depend on
nothing at all, the rest on `propext` and `Quot.sound` from `omega` and structure
equality, with `Classical.choice` reached by a single declaration; the Mathlib-backed
layers use the three standard classical axioms. What the suite pins is each theorem's
profile exactly, whatever it is, so a change to any of them is a build failure rather
than a footnote.) Second, each theorem is
applied to a _concrete witness_ whose premises are discharged — and, at the degenerate
boundary where a premise _fails_, shown genuinely excluded — so that no requirement is
satisfied *vacuously*: an empty quantifier or an unsatisfiable hypothesis would leave a
theorem true but empty, and the witness is what rules that out.

What a _proved_ status rests on is the stack {figref "architecture-cake"}[] draws: a
domain model's trust traces down through PhysLib and cslib, the two peers on Mathlib, and
through TorchLean with FloatLib under it, to Mathlib and then to the Lean kernel with its
three classical axioms — the one band that is believed rather than derived, checked, or
enumerated. The axiom profile pinned above is that band's cost, stated per theorem.

# Why a calculus, not a taxonomy

PropertyKindCalculus continues two lines of machine-checkable metrology modeling — the
descriptive one, which runs from QUDV through an OML vocabulary to SysML v2, and the
mechanized one, which indexes quantities by dimension inside a proof assistant — and
inherits its problem statement from exactly where each of them stops.

## From QUDV to an OML metrology vocabulary

OMG SysML 1.2 introduced
[QUDV](https://www.omgwiki.org/OMGSysML/doku.php?id=sysml-qudv:quantities_units_dimensions_values_qudv)
(Quantities, Units, Dimensions, Values) as a library for declaring quantity
kinds, units, and their dimensional factoring; QUDV's foundations were then
revised substantially across SysML 1.3 and 1.4.

In parallel, a formalization in OML — leveraging the semantics of OWL2-DL for
classification-based reasoning — reworked those foundations, the quantity-kind
and unit _stereotypes_ carried by SysML, to align them with Dybkær's _An
Ontology on Property_. That effort became the
[opencaesar metrology vocabulary](https://github.com/opencaesar/metrology-vocabularies),
whose current version combines the updates and motivations of the VIM4 2nd
Committee Draft (2CD, 2023-07-31) with Dybkær's ontological grounding. OWL2 (SROIQ) carries the metrology
_taxonomy_ well: specialization, the general-vs-individual quantity distinction
(encoded as concept vs. instance), dimensional factoring, and OWL2-DL/SPARQL
consistency checks over units.

Where a description logic stops is visible in that vocabulary's own _dimensional
analysis_: computing a derived quantity's dimension from its factors is an
arithmetic induction that has to be pushed out of OWL2 into SPARQL 1.1 Update,
and even there it is brittle — updates report success while inserting no triples,
because "update succeeded" is not a statement about _what was established_.
Dimension arithmetic sits right at that boundary; the kind interaction algebra
and the algebraic _laws_ are past it.

## What a description logic cannot express

A description logic captures the _taxonomy_ but is structurally unable to capture
the _calculus_. The recurring gap is arithmetic, operations,
definedness-conditions, laws, and proofs:

- *Dimension arithmetic* ($`\dim(a\cdot b) = \dim a + \dim b`): OWL2 has no
  datatype arithmetic; in Lean it is an ordinary function with a homomorphism
  theorem.
- *The interaction algebra* (torque $`\times` angle $`=` energy): role chains
  are binary, regular, and carry no arithmetic side-conditions; in Lean it is a
  ternary relation with a dimensional-coherence proof obligation.
- *Scale-type operator gating* (which of $`=,<,+,\times` are *defined*): DL has
  no operations; in Lean the scale indexes which typeclasses apply, and
  monotonicity of availability is a proved meta-theorem.
- *Extensivity* ($`\mathrm{value}(\text{whole}) = \sum \mathrm{value}(\text{parts})`):
  no quantified arithmetic in DL; in Lean it is a $`\forall`-theorem.
- *Units* (a unit is a chosen value of a kind; conversion is a ratio): no
  arithmetic in DL; in Lean it is a definition with a round-trip theorem.
- *Meta-theorems* (specialization is a preorder; $`\dim` is a homomorphism): a
  DL reasoner checks *consistency*, not *laws* — proving the laws is the point.

## SysML v2: a quantity model organized by value representation

OMG's current generation ships a standard-library treatment of quantities and
units, examined here at tag
[SysML v2, 2026-04](https://github.com/Systems-Modeling/SysML-v2-Release/tree/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units)
(its `Quantities`, `MeasurementReferences`, and ISQ packages). Read against
Dybkær, it is built around a different organizing axis than the one taken here as
primary, and the contrast is the cleanest way to say what a *kind-primary* model
buys.

### The evidence: representation is the root, kind is a leaf

The quantity-value hierarchy is rooted in *value representation*, not in quantity kind.
The most general value is `TensorQuantityValue`, a tensor of any order, and the
specialization chain runs *toward* the scalar, each more specific type being a
lower-order tensor — `VectorQuantityValue :> TensorQuantityValue`, then
`ScalarQuantityValue :> VectorQuantityValue`
([SysML v2, 2026-04 — Quantities.sysml, lines 17–46](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/Quantities.sysml#L17-L46)):
$$`\text{Scalar} \sqsubseteq \text{Vector} \sqsubseteq \text{Tensor}.`
So a scalar *is a* tensor of order 0 and a vector *is a* tensor of order 1. What
a value's type primarily records is the apparatus of that representation:
- its tensor order,
- the split of that order into *contravariant* and *covariant* indices — the attributes `contravariantOrder` and `covariantOrder` on
`TensorQuantityValue`, constrained to sum to the order
([SysML v2, 2026-04 — Quantities.sysml, lines 33–36](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/Quantities.sysml#L33-L36))
- whether a vector is bound or free, and
- a matching measurement reference (tensor / vector / scalar) carrying the coordinate frame and its transformations.

Each of these is a statement about *how a quantity is measured, coordinatized, and
valued*, not about *what kind of property* it is.
The contravariant/covariant split is the sharpest case of this representation-centric view — the one
record-field that is *unambiguously* representational, on three escalating counts.

1. *Pure coordinate bookkeeping.* It records only how a value's components
   transform under a change of frame — nothing about what the quantity *is*. The
   other three fields each record a facet of the quantity itself:
   - tensor order tracks its mathematical character,
   - bound-versus-free is a genuine physical distinction (and one the library actually uses), and
   - the measurement reference
   names a dimension and a frame.

  The variance split alone carries no information about the quantity kind.

2. *Not quantity-invariant.* Using the metric to raise a covariant (lower) index
   or lower a contravariant (upper) one moves a unit between the two counts — say
   from `contravariantOrder` 2, `covariantOrder` 0 to a mixed 1 and 1 — while the
   order, and the physical quantity, stay fixed. That the quantity is unchanged is a
   fact of *tensor algebra* — the metric's raising/lowering isomorphism — not a SysML
   v2 statement: the library defines no raise- or lower-index operation, so it would
   record the two splits as distinct `TensorQuantityValue`s with nothing to mark them
   as one quantity. A feature that a pure change of representation can move while the
   quantity is held fixed is thus a property of the representation, not of the
   quantity's kind. Hold the quantity fixed and the other three fields are pinned with
   it — order, bound-status, and reference do not change — so the variance split is the
   one field free to vary while the modeled quantity stays put (worked through just below).

3. *Empirically inert.* The split is declared on the abstract root and named by
   its constraint, yet assigned by *no* quantity anywhere in the library: even the
   genuine order-2 kinds — `Cartesian3dStressTensor`, with strain and moment of
   inertia alongside it — inherit the two slots and leave them unset, fixing only
   `isBound`, `num`, and `mRef`
   ([SysML v2, 2026-04 — ISQMechanics.sysml, lines 730–746](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/ISQMechanics.sysml#L730-L746)).
   The apparatus is carried at the root whether or not any kind exercises it. By
   contrast `isBound` *is* used (88 free against 7 bound), so the point is precise
   rather than blanket: bound-versus-free is live machinery, while the variance
   split is declared-but-unexercised overhead inherited from the tensor root.

To see why the second count bites — and what the model *loses* by it — follow the
library's own machinery. `Cartesian3dStressTensor` stores its value as
`num: Real[9]`, nine bare reals, with the variance split left blank (same
listing). In an orthonormal Cartesian frame that omission is harmless: under the
Euclidean metric the contravariant components $`\sigma^{ij}`, the mixed
$`\sigma^i{}_j`, and the covariant $`\sigma_{ij}` are numerically equal, so it
does not matter which the nine numbers are. But `TensorCalculations::transform` is
defined to carry a tensor value from a source frame to a target frame through a
`CoordinateTransformation`
([SysML v2, 2026-04 — TensorCalculations.sysml, lines 45–49](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/TensorCalculations.sysml#L45-L49),
[MeasurementReferences.sysml, lines 126–135](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/MeasurementReferences.sysml#L126-L135)),
and the transformation rule is keyed on the split: a contravariant index
transforms by the Jacobian of the coordinate change, a covariant index by its
inverse — mutually inverse rules, so the two generally yield different numbers.
Move to a frame where they differ — any non-orthonormal frame, which is to say the
everyday cylindrical, spherical, or material coordinates of continuum mechanics —
and the nine numbers transform by *different* rules depending on a datum the model
declared but never filled in.

What is missing, then, is the ability to transform an order-2 (or higher-order)
quantity between frames *at all*: the `transform` contract cannot be met without
the split, so for exactly the quantities where it would matter the operation is
underdetermined. And the gap is *silent*. The concrete types are pinned to a
Cartesian frame, where the omission never shows; the model type-checks and looks
complete, and fails only where one would actually rely on it — in the curvilinear
frames it was never exercised in. That is precisely a representational hole that
validation cannot see: correct on every case anyone tested, wrong on the first
case anyone needed.

The lone constraint the library attaches to the split sharpens the reading.
`orderSum` requires `contravariantOrder + covariantOrder == order`
([SysML v2, 2026-04 — Quantities.sysml, line 36](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/Quantities.sysml#L36)).
Metrologically it is a well-formedness invariant, not a statement about the
quantity: it says only that the chosen split must be a valid partition of the
quantity's actual order. Its content is that *order is the frame-invariant datum
and the split is a convention that must respect it* — raising or lowering an index
slides one unit between `covariantOrder` and `contravariantOrder` but holds their
sum, the order, fixed. So `orderSum` is exactly what makes *the same quantity, a
different split* formally coherent: the order — which carries the quantity's
mathematical character — is conserved while the representation changes underneath
it. It constrains nothing metrological: not dimension, unit, scale, or kind, only
that the coordinate bookkeeping adds up. The one rule SysML v2 writes about
variance is thus itself a pure-representation consistency check — the section's
thesis in miniature.

The kind-of-quantity sits one level *down*, as a leaf, and the source is decisive
on this point: there is no first-class "kind" entity. Length, mass, temperature,
and the other base quantities are each declared as a *subtype of the scalar value
type* — `attribute def LengthValue :> ScalarQuantityValue` — with the dimension
carried only by the corresponding unit's `quantityDimension`, e.g. `LengthUnit`
([SysML v2, 2026-04 — ISQBase.sysml, lines 16–38](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/ISQBase.sysml#L16-L38)),
and that `quantityDimension` attribute itself lives on `ScalarMeasurementReference`
([SysML v2, 2026-04 — MeasurementReferences.sysml, lines 82–99](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/MeasurementReferences.sysml#L82-L99)).
In other words, "length-the-kind" exists only as (i) a nominal subtype hanging
beneath `ScalarQuantityValue` and (ii) a power-product of base quantities on its
unit — never as a property whose nature is named in its own right. To reach a
kind one must already have committed to a representation branch: the kind is
*nested under* the representation. The proportions confirm the weight — across the
ISQ library 319 kinds are declared on the scalar branch, against 2 vector, 4
tensor, and 51 fixed-three-vector kinds.

That places the concern precisely. A valued quantity has two independent
classification axes:

- *(A) kind-of-property* — its nature, fixed by Dybkær's examination principle,
  common to all mutually comparable quantities;
- *(B) value representation* — scalar / vector / tensor order, coordinate frame,
  bound-versus-free — what SysML v2 packages as the measurement reference.

Dybkær's ontology lives entirely on axis (A) and is deliberately *agnostic* to
(B): whether a position is recorded as one number, three Cartesian components, or
a tensor in a chosen frame does not change *what kind of property* it is. SysML
v2 makes axis (B) the root and nests (A) beneath it. The model even flags the
departure from its own source: it quotes the VIM3 "quantity" Note 5 — "A quantity
as defined here is a scalar. However, a vector or a tensor, the components of which
are quantities, is also considered to be a quantity" — then notes that "the rest
of \[VIM\] does not explicitly define how tensor and vector quantities can be or
should be supported"
([SysML v2, 2026-04 — MeasurementReferences.sysml, lines 29–31](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/MeasurementReferences.sysml#L29-L31)).
The tensor-rooted hierarchy is thus SysML's own interpretation, and it *inverts*
the VIM's priority — both the quoted VIM3 and the VIM4 2CD (quantity, 1.1 Note 4:
"As defined here, quantities are scalar … vectors, and tensors are considered
quantities in a broader sense if their components are (scalar) quantities") make
the quantity fundamentally scalar, with vectors and tensors as composites *of*
scalar quantities; SysML v2 makes the tensor primary and the scalar the degenerate
order-0 case.

### How PropertyKindCalculus takes the kind as root instead

PropertyKindCalculus inverts the nesting: axis (A) is the root. A kind-of-property is a
first-class value (`KindOfProperty`), and a quantity is indexed *by its kind* —
`Quantity (k : KindOfProperty)` — so the kind is fixed before, and independently
of, any choice of how the value is recorded. Dimension is not the organizing
principle but a forgetful functor $`\dim : \mathrm{Kind} \to \mathrm{Dimension}`
that *certifies* coherence without *deciding* what is allowed (developed in the
next section). Two consequences fall out directly: two kinds that share a
dimension remain distinct types — so the dimension-1 disambiguation is
expressible — and an operation across kinds is a type error rather than a silent
success. Value representation — the axis SysML v2 puts at the root — sits here as an
*orthogonal* index over the kind, never a layer the kind hangs beneath: R20's
`InFrame f var k R` adds the frame and the variance above a `Quantity k R` whose kind
was already fixed without reference to either.

### The two designs side by side

:::iso_doc_table sysmlComparisonTable
:::

The table is honest in both directions: SysML v2's representation-first design
buys real, first-class machinery for coordinate frames, transformations, and
stress and strain tensors that systems engineering genuinely needs. R20 supplies the
Cartesian part of it — frames, the three variances, the scalar product and its
invariance — while curvilinear coordinates and the covariant/contravariant split
remain machinery PropertyKindCalculus does not yet have. The claim is not that one
model is right; it is that the axes are *orthogonal and should not be nested*, and
R20 is that claim carried out rather than asserted: the frame index sits *over* a
kind that was fixed without it.

### Limitations of the SysML v2 approach

Rooting the hierarchy in representation has three consequences that bear directly
on PropertyKindCalculus's problem statement:

1. *A kind cannot be named without first choosing a representation, so one kind
   fragments.* Position is a single kind-of-property, yet appears as
   `CartesianPosition3dVector`, `CylindricalPosition3dVector`,
   `SphericalPosition3dVector`, and `PlanetaryPosition3dVector` — individuated by
   *coordinate frame*, not by the nature of the property. The cylindrical and
   spherical forms even carry mixed-dimension components (a length and two
   angles), so the single documented "quantity dimension $`\mathrm{L^1}`" does not
   survive its own representations
   ([SysML v2, 2026-04 — ISQSpaceTime.sysml, lines 304–353](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/ISQSpaceTime.sysml#L304-L353)).
2. *The within-dimension conflation is left untouched.* On the scalar branch the
   dimension is the only discriminator, so volumetric and gravimetric water
   content, relative permittivity, reflectivity, and emissivity remain
   indistinguishable — exactly the confusion that motivates PropertyKindCalculus. Putting
   representation at the root does nothing about it; the two are orthogonal.
3. *The calculus is kind- and dimension-blind.* Scalar addition is declared
   `ScalarQuantityValue × ScalarQuantityValue → ScalarQuantityValue`, so adding a
   length to a mass is well-typed; nothing gates an operation on agreeing kind or
   dimension
   ([SysML v2, 2026-04 — QuantityCalculations.sysml, line 29](https://github.com/Systems-Modeling/SysML-v2-Release/blob/2026-04/sysml.library/Domain%20Libraries/Quantities%20and%20Units/QuantityCalculations.sysml#L29)).

## Mechanization: what a dimension index still cannot separate

The other line is mechanization, and its strongest prior result is a formalization of
the ISQ and the SI in a proof assistant
{Manual.citep foster_automated_reasoning_for_physical_quantities}[]: a quantity carries
its dimension as a type index, so dimensionally incoherent arithmetic is rejected by the
type checker rather than deferred to a run-time check.

That is a real calculus, and it is one this work carries too — as $`\dim`, the forgetful
functor of point 5 of the next subsection, whose job is to certify. What it is not is a kind layer.
Indexing on the dimension collapses the fibers of $`\dim`: volumetric and gravimetric
water content, relative permittivity and reflectivity, torque and energy each share an
index and are therefore one type, so the distinction a kind-of-property exists to draw
cannot be stated there, let alone enforced. Neither do the axes that hang off a kind
rather than off a dimension follow from it — the scale that decides which operators are
defined, the interaction algebra, the dedicated kind, the aggregation laws. Dimensional
coherence remains necessary; it was never sufficient.

## How the calculus maps into Lean

Two things in particular resist a DL encoding: the _interaction algebra_ (which
kind $`\times` which kind $`=` which kind, a _partial_ relation with arithmetic
side-conditions, not a role chain), and the difference between _instantiation_
and _subtyping_ (that a radius _is a_ length, versus that this pencil's length
_is an instance of_ the length kind — conflated by punning in OWL). In Lean both
map cleanly, and the mapping _is_ the design:

1. *Kinds are type-level parameters.* `Quantity (k : KindOfProperty) (R : Type)` — a
   kind indexes a _type_, not a value of one universal `Quantity` class, and a unit
   `RealUnit k` is a distinguished quantity of that same kind (the {ref "units"}[Units chapter]), so
   "a metre" and "a unit of gravimetric water content" inhabit different types. This is
   the move OWL cannot make.

2. *Specialization (⊑) induces coercions between types.* It lives on that
   parameter: `Quantity Radius R → Quantity Length R` is sound — a
   radius _is a_ length — and the reverse is not. Up-casting to a parent kind is
   an explicit, visible loss of information.

3. *Instantiation is term-of-type, not subtyping.* The length of a pencil is a
   _term_ `pencil : Quantity Length ℝ := .attest "read off the ruler" 5.2` — a value
   of that type, related to its kind by typing/instantiation, never by subtyping (and,
   being a mint, one of the boundary sites the {ref "paradigm"}[audit] enumerates). The
   general/individual distinction _is_ the type/term distinction.

4. *The kind algebra is a partial typed algebra, not a group.* PhysLib's
   `Dimension` is a _total_ `CommGroup` — multiply, divide, invert anything.
   Kinds are not: `Torque × Angle = Work` is meaningful; `Torque + Energy` must
   be _blocked_ even though the dimensions match; `FuelConsumption × Rainfall` is
   an error (Flater's own example). The meaningful products are encoded as a
   relation surfaced through typeclass resolution — Flater's "map kinds onto
   classes + operator overloading," lifted into Lean's elaborator.

5. *Dimension is a soundness functor, not the primary type.* In QUDV and most
   quantity libraries dimension is the _primary_ classifier: two quantities
   interoperate exactly when their dimensions agree — which is precisely the move
   that collapses every dimension-one quantity into one indistinguishable type.
   PropertyKindCalculus inverts the dependency: the _kind_ is the primary type-level
   index, and dimension is recovered as a forgetful functor $`\dim : \mathrm{Kind}
   \to \mathrm{Dimension}`. Its job is _certification_, not decision — the
   coherence theorem `KMul k₁ k₂ k₃ → dim k₃ = dim k₁ · dim k₂` proves every
   product the kind algebra admits is dimensionally consistent — but `dim` never
   decides whether an operation is _allowed_; the kind relation does. Agreeing
   dimensions are necessary, not sufficient.

6. *Specialization (⊑) is a preorder — a lattice, not a tree.* Flater stresses
   this (citing Formal Concept Analysis): a kind can specialize several parents.
   Unit-1 subtyping (Flater §6) is then just the _dimension-1 slice_ of that kind
   lattice — and nothing forces it to be uniform: units of plane angle, for one,
   could carry their own subtyping reflecting the different measurement
   principles by which they are realized.

7. *The numeric carrier is a type parameter, bounded by a typeclass (R10).* A
   scalar quantity is `Quantity (k : KindOfProperty) (R : Type)` with the arithmetic
   on $`R` supplied by a `Carrier` typeclass — the kind fixes *what is measured*,
   $`R` fixes *in what numbers*. Everything above $`R` (kind discrimination, scale
   gating, the dimension functor, the interaction algebra, extensivity) is written
   once, against the typeclass, and is reused verbatim at every $`R` (the additivity
   laws, for one, are proved a single time over any lawful carrier and hold at `ℝ`
   and `Int` with no per-carrier proof). This is the architecture TorchLean already runs:
   models are written against a `Context α` typeclass (arithmetic + transcendentals
   + comparison) and instantiated at `α := ℝ` for the *spec*, `α := FP32` for the
   finite *rounding* model, and `α := IEEE32Exec` for the *executable* IEEE-754
   kernel — the *same* source elaborated at three carriers. The kind layer here is
   the missing index *above* that carrier: TorchLean makes a tensor polymorphic in
   its scalar type; PropertyKindCalculus makes the scalar polymorphic in its *kind*,
   and the two indices compose. Crucially the carriers are bridged by *refinement
   theorems* (`toReal (op_exec x) = round (op_real (toReal x))`), so a law proved at
   $`\mathbb{R}` is not stranded in the proof world — it descends to the float that
   runs. A description logic has no type parameters and no typeclasses, so this
   whole axis is unavailable to it; here it is the ordinary discipline of
   parametric polymorphism.

The trigger was concrete. PhysLib's `Dimension` makes all dimension-one
quantities equal, so it cannot distinguish volumetric ($`\mathrm{L^3/L^3}`) from
gravimetric ($`\mathrm{M/M}`) soil moisture, nor either from permittivity,
reflectivity, or emissivity. Every dangerous soil-moisture confusion is
dimension one. Indexing quantities and units by *kind* is what restores the
distinction — this is the dimension-1 disambiguation capstone in the
{ref "units"}[Units chapter].

# How to read the status
%%%
tag := "how-to-read-the-status"
%%%

Nodes that link a real declaration with `(lean := "PropertyKindCalculus.…")` report
their *proved* status straight from the checked, sorry-free core. The nodes that link
none are the authoring steps of the _write once, correctly_ recipe: they say how a model
is composed, and carry nothing to prove. The headline deliverables are tagged `capstone`,
and the status summary at the end reports the current counts. The
{deftech}[blueprint dependency graph]{index}[blueprint dependency graph] drawn beside that
summary is the graph of these nodes and their `uses` edges — a picture of this document,
and not one of the graphs the calculus itself defines; those are named and kept apart in
{ref "capstones"}[the capstone chapter], and every term of the calculus is fixed by
{ref "terminology"}[the dictionary].

{include 0 PropertyKindCalculusBlueprint.Chapters.HCP}

{include 0 PropertyKindCalculusBlueprint.Chapters.Spine}

{include 0 PropertyKindCalculusBlueprint.Chapters.Capstones}

{include 0 PropertyKindCalculusBlueprint.Chapters.Foundations}

{include 0 PropertyKindCalculusBlueprint.Chapters.DedicatedKind}

{include 0 PropertyKindCalculusBlueprint.Chapters.Units}

{include 0 PropertyKindCalculusBlueprint.Chapters.Dimension}

{include 0 PropertyKindCalculusBlueprint.Chapters.ScaleSpanning}

{include 0 PropertyKindCalculusBlueprint.Chapters.Interaction}

{include 0 PropertyKindCalculusBlueprint.Chapters.FunctionCalculus}

{include 0 PropertyKindCalculusBlueprint.Chapters.Extensivity}

{include 0 PropertyKindCalculusBlueprint.Chapters.ObjectTypes}

{include 0 PropertyKindCalculusBlueprint.Chapters.MetrologicalModularity}

{include 0 PropertyKindCalculusBlueprint.Chapters.WriteOnce}

{include 0 PropertyKindCalculusBlueprint.Chapters.VerifiedFramework}

{include 0 PropertyKindCalculusBlueprint.Chapters.Uncertainty}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part3}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part4}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part5}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part6}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part7}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part8}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part9}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part10}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part11}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part12}

{include 0 PropertyKindCalculusBlueprint.Chapters.Iso80000Part13}

{include 0 PropertyKindCalculusBlueprint.Chapters.CrossReferences}

{include 0 PropertyKindCalculusBlueprint.Chapters.StandardsReference}

{include 0 PropertyKindCalculusBlueprint.Chapters.UsingTheLibrary}

{include 0 PropertyKindCalculusBlueprint.Chapters.ModelTemplate}

{include 0 PropertyKindCalculusBlueprint.Chapters.DeploymentTemplate}

{include 0 PropertyKindCalculusBlueprint.Chapters.Terminology}

{blueprint_graph}

{blueprint_summary}

# License

PropertyKindCalculus and this blueprint are released under the Apache License,
Version 2.0 (SPDX `Apache-2.0`; [license text](https://www.apache.org/licenses/LICENSE-2.0)).

Copyright (c) 2026 California Institute of Technology (Caltech). U.S. Government
sponsorship acknowledged.
