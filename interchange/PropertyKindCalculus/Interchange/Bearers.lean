/-
# `Bearers` — a model's bearer layer, as the same-system rule takes it

`PropertyKindCalculus.SameSystem` adjudicates a formula from its operands' bearers, the
declared systems, and the links a bearer travels by. This module turns the bearer layer of a
`PkcModel` into exactly those inputs, and nothing more: the verdicts are `SameSystem.check`'s,
which the generated Lean module states as theorems for the kernel to recompute.

Three things are decided here, each from a model reference and none from a node name:

* **the owner** of a feature is the part it is reached through, an individual if the model
  declares it one;
* **the stated bearer** of a feature is the `bearer` of a port whose `value` references the
  feature, by its path or by the feature of the definition it is;
* **a formula is an extensive sum** when it is nothing but additions and each operand is the
  `value` of a port whose node the module classes `extensive`, all of one kind.
-/

module

public import PropertyKindCalculus.SameSystem
public import PropertyKindCalculus.Interchange.Model

@[expose] public section Blanket

namespace PropertyKindCalculus.Interchange.Bearers

open PropertyKindCalculus.Interchange
open PropertyKindCalculus.SameSystem (PartName FeaturePath)

/-- A part as a bearer: an individual if the model declares it one. -/
def bearerOfPart (m : PkcModel) (part : PartName) : SameSystem.Bearer :=
  match m.parts.find? (·.name == part) with
  | some ⟨_, .individual⟩ => .individual part
  | _ => .usage part

/-- **Does a port type a feature?** -/
inductive Typing where
  /-- The port's `value` references the feature. -/
  | types
  /-- The port has no `value`, or it references another feature. -/
  | typesNot
deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether the port types the feature, by its `value` reference. A port on a feature types
its redefinitions; a port on a redefinition does not type the feature it redefines. -/
def Port.typing (p : Port) (r : QuantityRef) : Typing :=
  match p.value with
  | none => .typesNot
  | some v =>
    if v == .ofPath r.path || some v == r.feature || r.redefinitions.contains v then .types else .typesNot

/-- The ports that type a feature, each with the module that declares it. -/
def typingPorts (m : PkcModel) (r : QuantityRef) : List (MetrologyModule × Port) :=
  m.modules.flatMap fun b => (b.ports.filter fun p => Port.typing p r == .types).map fun p => (b, p)

/-- The bearer the model states for a feature: the `bearer` of a port that types it. Two
ports stating different bearers state none, and the rule does not pick one by their order. -/
def stated (m : PkcModel) (r : QuantityRef) : Option SameSystem.Bearer :=
  match ((typingPorts m r).filterMap (·.2.bearer)).eraseDups with
  | [] => none
  | [b] => some (bearerOfPart m b)
  | bs => some (.unknown (.statedOf bs))

/-- The kinds a module classes `extensive` for the feature, by the ports that type it. -/
def extensiveKinds (m : PkcModel) (r : QuantityRef) : List KindName :=
  (typingPorts m r).filterMap fun (b, p) =>
    if b.aggregations.any fun a => a.node == p.node.name && a.cls == .extensive
    then some p.kind else none

/-- **Are features all of one extensive kind?** -/
inductive Extensivity where
  /-- A module classes each of them `extensive`, at one kind they share. -/
  | ofOneExtensiveKind
  /-- Some feature is of no extensive kind, or no extensive kind is shared by all (a sum
  over two extensive kinds is no total of either), or there is no feature. -/
  | notOfOne
deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether the features are all of one kind a module classes `extensive`. -/
def extensive (m : PkcModel) (rs : List QuantityRef) : Extensivity :=
  match rs with
  | [] => .notOfOne
  | r :: rest =>
    if (extensiveKinds m r).any fun k => rest.all fun r' => (extensiveKinds m r').contains k
    then .ofOneExtensiveKind else .notOfOne

/-- Every feature the formulas and the links reach, once each. -/
def refs (m : PkcModel) : List QuantityRef :=
  (m.formulas.flatMap (·.operands) ++ m.links.flatMap fun l => [l.source, l.target]).foldl
    (init := []) fun acc r => if acc.any (·.path == r.path) then acc else acc ++ [r]

/-- The features as sites of the rule. -/
def sites (m : PkcModel) : List SameSystem.Site :=
  (refs m).map fun r =>
    { path := r.path
      owner := match r.part with
        | some p => bearerOfPart m p
        | none => .unknown .noPart
      -- the payload of a flow is not its receiver's merely by arriving, port or no port
      crossing :=
        if m.links.any fun l => l.kind == .flow && l.target.path == r.path then .crosses
        else r.crossing
      stated := stated m r }

/-- The links a bearer travels by. -/
def links (m : PkcModel) : List SameSystem.Link :=
  m.links.map fun l => { source := l.source.path, target := l.target.path }

/-- The declared systems. -/
def systems (m : PkcModel) : List SameSystem.SystemDecl :=
  m.composites.map fun c => { name := c.name, sort := c.sort, whole := c.whole, parts := c.parts }

/-- A formula as the rule takes it. -/
def formula (m : PkcModel) (f : Formula) : SameSystem.Formula :=
  { name := f.name
    sum := match f.shape, f.function, extensive m f.operands with
      | .sum, none, .ofOneExtensiveKind => .ofExtensiveKind
      | _, _, _ => .other
    operands := f.operands.map (·.path) }

/-- **A formula with the verdict the rule gives it**: one entry of the report. -/
structure Adjudicated where
  /-- The formula. -/
  formula : Formula
  /-- The verdict on it. -/
  verdict : SameSystem.Verdict
deriving Repr, Inhabited

/-- The entry as one line of text, where a report is printed. -/
def Adjudicated.render (a : Adjudicated) : String :=
  s!"{a.formula.name} = {a.formula.text}: {a.verdict.render}"

/-- The report: the verdict on each formula of the model, in model order. -/
def report (m : PkcModel) : List Adjudicated :=
  m.formulas.map fun f => ⟨f, SameSystem.check (systems m) (sites m) (links m) (formula m f)⟩

/-- The formulas the rule does not accept. -/
def unaccepted (m : PkcModel) : List Formula :=
  (report m).filterMap fun a => if a.verdict.outcome == .accepted then none else some a.formula

end PropertyKindCalculus.Interchange.Bearers

end Blanket
