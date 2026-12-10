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
  `value` of a port whose node the module classes `extensive`.
-/

module

public import PropertyKindCalculus.SameSystem
public import PropertyKindCalculus.Interchange.Model

@[expose] public section Blanket

namespace PropertyKindCalculus.Interchange.Bearers

open PropertyKindCalculus.Interchange
open PropertyKindCalculus (SameSystem.Bearer SameSystem.Site SameSystem.SystemDecl SameSystem.Verdict)

/-- A part as a bearer: an individual if the model declares it one. -/
def bearerOfPart (m : PkcModel) (name : String) : SameSystem.Bearer :=
  if m.parts.any fun p => p.name == name && p.individual then .individual name else .usage name

/-- Does the port type the feature, by its `value` reference? -/
def Port.types (p : Port) (r : QuantityRef) : Bool :=
  p.value.isSome && (p.value == some r.path || p.value == r.feature)

/-- The bearer the model states for a feature: the `bearer` of a port that types it. -/
def stated (m : PkcModel) (r : QuantityRef) : Option SameSystem.Bearer :=
  m.modules.findSome? fun b => b.ports.findSome? fun p =>
    if Port.types p r then p.bearer.map (bearerOfPart m) else none

/-- Is the feature of a kind a module classes `extensive`? -/
def extensive (m : PkcModel) (r : QuantityRef) : Bool :=
  m.modules.any fun b => b.ports.any fun p =>
    Port.types p r && b.aggregations.any fun a => a.node == p.node && a.cls == .extensive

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
        | none => .unknown "is a feature of no part"
      crossing := r.crossing
      stated := stated m r }

/-- The links a bearer travels by. -/
def links (m : PkcModel) : List (String × String) :=
  m.links.map fun l => (l.source.path, l.target.path)

/-- The declared systems. -/
def systems (m : PkcModel) : List SameSystem.SystemDecl :=
  m.composites.map fun c => { name := c.name, sort := ⟨c.sort⟩, whole := c.whole, parts := c.parts }

/-- A formula as the rule takes it. -/
def formula (m : PkcModel) (f : Formula) : SameSystem.Formula :=
  { name := f.name
    extensiveSum := f.sum && f.function.isNone && f.operands.all (extensive m)
    operands := f.operands.map (·.path) }

/-- The verdict on each formula of the model. -/
def verdicts (m : PkcModel) : List (Formula × SameSystem.Verdict) :=
  m.formulas.map fun f => (f, SameSystem.check (systems m) (sites m) (links m) (formula m f))

/-- One formula's line of the report. -/
def reportLine (f : Formula) (v : SameSystem.Verdict) : String :=
  s!"{f.name} = {f.text}: {v.render}"

/-- The report: one line a formula, in model order. -/
def report (m : PkcModel) : List String :=
  (verdicts m).map fun (f, v) => reportLine f v

/-- The formulas the rule does not accept. -/
def unaccepted (m : PkcModel) : List Formula :=
  (verdicts m).filterMap fun (f, v) => if v.accepted then none else some f

end PropertyKindCalculus.Interchange.Bearers

end Blanket
