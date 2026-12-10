/-
# Validation probes — the bearer of a quantity and the same-system rule

The acceptance cases of the same-system rule (`PropertyKindCalculus.SameSystem`), on the two
observatories of `sysml/examples/ObservatoryBearers.sysml`. Three files carry the model from
SysML to the kernel, and each step is checked here or beside here:

* `tests/fixtures/bearers/ObservatoryBearers.pkc.json` is the model as `ApiJson.read` reads
  it from OpenSysML's element form (`scripts/check-bearers.sh` regenerates it and compares);
* `Tests.Interchange.ObservatoryBearers` is the Lean module `EmitLean.emit` writes for it —
  compared with the emitter's output below — in which each verdict is a theorem the kernel
  recomputes;
* `tests/fixtures/bearers/ObservatoryBearers.bearers.txt` is the report, compared below.

The six cases of the acceptance table are then named one by one, with the four that cross an
interface. The reader's conventions for the bearer layer — an individual, a feature chain as
a formula's operand, a connector end's chain, a port's `value` and `bearer`, a composite —
are probed on a hand-built element list, as `Tests.Interchange.ApiJson` does for the DSL.
-/

module

public import PropertyKindCalculus.Interchange
public import PropertyKindCalculus.Tests.Interchange.ApiJson
public import PropertyKindCalculus.Tests.Interchange.ObservatoryBearers
meta import PropertyKindCalculus.SameSystem
meta import PropertyKindCalculus.Interchange
meta import PropertyKindCalculus.Tests.Interchange.ApiJson

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.Interchange.Bearers

open Lean PropertyKindCalculus PropertyKindCalculus.Interchange
open PropertyKindCalculus.Tests.Interchange.ApiJson (el ref lib binding litStr fre)

def modelJson : String := include_str "../../../fixtures/bearers/ObservatoryBearers.pkc.json"
def expectedReport : String := include_str "../../../fixtures/bearers/ObservatoryBearers.bearers.txt"
def generatedModule : String := include_str "ObservatoryBearers.lean"

def observatory : PkcModel :=
  match PkcModel.ofJsonString modelJson with | .ok m => m | .error _ => default

#guard observatory.packageName == ⟨"ObservatoryBearers"⟩

-- the report is the recorded one, and the kernel-checked module is the one the emitter writes
#guard "\n".intercalate ((Bearers.report observatory).map (·.render)) ++ "\n" == expectedReport
#guard EmitLean.emit observatory "PropertyKindCalculus.Tests.Interchange.ObservatoryBearers" == generatedModule

/-- The verdict on a formula of the observatory model, by name. -/
def verdict (name : String) : Option SameSystem.Verdict :=
  (Bearers.report observatory).findSome? fun a => if a.formula.name == ⟨name⟩ then some a.verdict else none

-- 1. counts and gain of one observatory: the same bearer
#guard verdict "Cases::southCharge" == some (.sameBearer ⟨"southObservatory"⟩)
-- 2. counts of one, gain of the other: rejected, naming both bearers and both operands
#guard verdict "Cases::mixedCharge" == some (.different
  [⟨⟨"southObservatory.rawCounts"⟩, ⟨"southObservatory"⟩⟩, ⟨⟨"observatory.detectorGain"⟩, ⟨"observatory"⟩⟩])
-- 3. a limit of an observatory against the masses of its telescope: two individuals of one
--    declared system
#guard verdict "Cases::southMargin" == some (.sameSystem ⟨"southSystem"⟩ ⟨"observatory"⟩)
-- 4. the same against the other telescope: no system holds them
#guard (verdict "Cases::mixedMargin").map (·.outcome) == some .rejected
#guard (verdict "Cases::mixedMargin").map (fun v => v.ground.startsWith
  "different bearers: southObservatory.massLimit is of southObservatory; telescope.primaryMirror.mass is of telescope")
  == some true
-- 5. the mass of both telescopes: an aggregation of an extensive kind
#guard verdict "Cases::bothMass" == some .aggregation
-- 6. the mixed formula over parts that are not individuals: not decided, and not accepted
#guard verdict "Cases::plainMixedCharge" == some (.cannotAdjudicate
  [.notIndividual ⟨"plainSouth"⟩, .notIndividual ⟨"plainNorth"⟩])
#guard (verdict "Cases::plainMixedCharge").map (·.outcome) == some .undecided
-- operands reached through one usage have one bearer, individuals or not
#guard verdict "Cases::plainCharge" == some (.sameBearer ⟨"plainSouth"⟩)

-- A quantity that crosses an interface is not its receiver's: the flow and the binding bring
-- the detector as bearer, which one system holds with the processor…
#guard verdict "Crossing::flowed" == some (.sameSystem ⟨"Crossing::southChain"⟩ ⟨"detector chain"⟩)
-- …and the interface brings it to a processor no system holds with it
#guard verdict "Crossing::connected" == some (.different
  [⟨⟨"Crossing::northProcessor.feed.counts"⟩, ⟨"Crossing::detector"⟩⟩,
   ⟨⟨"Crossing::northProcessor.gain"⟩, ⟨"Crossing::northProcessor"⟩⟩])
-- the payload of a flow into a plain attribute is the detector's too
#guard verdict "Crossing::receivedCharge" == some (.different
  [⟨⟨"Crossing::northProcessor.received"⟩, ⟨"Crossing::detector"⟩⟩,
   ⟨⟨"Crossing::northProcessor.gain"⟩, ⟨"Crossing::northProcessor"⟩⟩])
-- with nothing stated and nothing propagated there is no bearer
#guard (verdict "Crossing::dangling").map (·.outcome) == some .undecided
-- the bearer a port states overrides the part the feature is reached through
#guard verdict "Crossing::stated" == some (.sameBearer ⟨"Crossing::detector"⟩)

-- a port on a feature its definition declares classes that feature in every usage
#guard verdict "Nested::weights" == some .aggregation
-- two usages' inherited individuals are two individuals, not the one declaration they share
#guard verdict "Nested::crossed" == some (.different
  [⟨⟨"Nested::rack1.sensor.reading"⟩, ⟨"Nested::rack1.sensor"⟩⟩,
   ⟨⟨"Nested::rack2.sensor.gain"⟩, ⟨"Nested::rack2.sensor"⟩⟩])
#guard verdict "Nested::own" == some (.sameBearer ⟨"Nested::rack1.sensor"⟩)

-- an inherited part is listed when the model refers to it, and only then
#guard (observatory.parts.filter (·.name.name.startsWith "Nested::")).map (·.name.name) ==
  ["Nested::rack1", "Nested::rack2", "Nested::tree", "Nested::rack1.sensor", "Nested::rack2.sensor",
   "Nested::tree.left.left.leaf", "Nested::tree.right.leaf"]
-- a formula reaches as deep into a definition that contains itself as its paths go
#guard verdict "Nested::deep" == some (.different
  [⟨⟨"Nested::tree.left.left.leaf.reading"⟩, ⟨"Nested::tree.left.left.leaf"⟩⟩,
   ⟨⟨"Nested::tree.right.leaf.gain"⟩, ⟨"Nested::tree.right.leaf"⟩⟩])

-- what the rule does not accept is exactly the rejected and the undecided
#guard (Bearers.unaccepted observatory).map (·.name.name) ==
  ["Cases::mixedCharge", "Cases::mixedMargin", "Cases::plainMixedCharge", "Crossing::connected",
   "Crossing::receivedCharge", "Crossing::dangling", "Nested::crossed",
   "Nested::deep", "Edge::relayed", "Edge::withPlain"]
-- a port definition directs across what the definition it specializes does
#guard verdict "Edge::relayed" == some (.different
  [⟨⟨"Edge::sink.feed.counts"⟩, ⟨"Edge::source"⟩⟩, ⟨⟨"Edge::sink.gain"⟩, ⟨"Edge::sink"⟩⟩])
-- a feature of no part has the bearer of the feature it is bound to
#guard verdict "Edge::bound" == some (.sameBearer ⟨"Edge::source"⟩)
-- a port that types a redefinition in a definition types it in every usage of the definition
#guard verdict "Edge::volumes" == some .aggregation
-- and not the feature it redefines: a part of the base definition is outside the sum's kind
#guard (verdict "Edge::withPlain").map (·.outcome) == some .undecided

#guard verdict "Edge::crated" == some .aggregation

-- Without the declared system, case 3 is a rejection: owning or referencing makes no system.
#guard SameSystem.check [] (Bearers.sites observatory) (Bearers.links observatory)
    ⟨⟨"southMargin"⟩, .other, [⟨"southObservatory.massLimit"⟩, ⟨"southTelescope.mountControl.mass"⟩]⟩
  == .different [⟨⟨"southObservatory.massLimit"⟩, ⟨"southObservatory"⟩⟩, ⟨⟨"southTelescope.mountControl.mass"⟩, ⟨"southTelescope"⟩⟩]
-- The same parts under another sort are another system, and the verdict names the sort.
#guard SameSystem.adjudicate [⟨⟨"survey"⟩, ⟨"survey"⟩, ⟨"observatory"⟩, [⟨"southObservatory"⟩]⟩] .other
    [⟨⟨"a"⟩, .individual ⟨"observatory"⟩⟩, ⟨⟨"b"⟩, .individual ⟨"southObservatory"⟩⟩]
  == .sameSystem ⟨"survey"⟩ ⟨"survey"⟩
-- A sum is exempt only when it is of an extensive kind.
#guard SameSystem.adjudicate [] .other [⟨⟨"a"⟩, .individual ⟨"x"⟩⟩, ⟨⟨"b"⟩, .individual ⟨"y"⟩⟩]
  == .different [⟨⟨"a"⟩, ⟨"x"⟩⟩, ⟨⟨"b"⟩, ⟨"y"⟩⟩]

-- The model reads back from its JSON unchanged, and the DSL emission states the composites
-- and says what of the bearer layer it leaves to the model's own SysML.
#guard (match PkcModel.ofJsonString observatory.toJsonString with | .ok m => m == observatory | .error _ => false)
#guard ((EmitSysml.emit observatory).splitOn "#composite part southSystem : Composite").length == 2
#guard ((EmitSysml.emit observatory).splitOn "// formula Cases::southCharge = Signal(").length == 2
#guard ((EmitSysml.emit observatory).splitOn "ref :>> value ::> Subsystem::mass;").length == 2

/-! ## The reader, on a hand-built element list -/

def library : List Json :=
  [lib "PKC" "Package" "PKC" [("qualifiedName", Json.str "PKC")],
   lib "K_Module" "MetadataDefinition" "ModuleOf" [("declaredShortName", Json.str "module")],
   lib "K_Composite" "MetadataDefinition" "CompositeOf" [("declaredShortName", Json.str "composite")],
   lib "KP_node" "AttributeUsage" "node", lib "KP_kind" "AttributeUsage" "kind", lib "KP_dir" "AttributeUsage" "dir",
   lib "KP_value" "ReferenceUsage" "value", lib "KP_bearer" "ReferenceUsage" "bearer",
   lib "C_sort" "AttributeUsage" "sort", lib "C_whole" "ReferenceUsage" "whole", lib "C_parts" "ReferenceUsage" "parts",
   lib "PD_input" "EnumerationUsage" "input" [("qualifiedName", Json.str "PKC::Modules::PortDir::input")]]

/-- A named element of the model package `M`, owned by `owner`. -/
def named (id type name owner qualified : String) (props : List (String × Json) := []) : Json :=
  el id type ([("declaredName", Json.str name), ("owner", ref owner),
    ("qualifiedName", Json.str s!"M::{qualified}")] ++ props)

/-- A `ref` feature of a DSL record: `ref :>> field ::> target` (or `:> field`, a subsetting). -/
def refFeature (id owner target : String) (root : String × String) : List Json :=
  [el id "ReferenceUsage" [("owner", ref owner)],
   el s!"{id}_r" root.1 [("owner", ref id), (if root.1 == "Redefinition" then "redefinedFeature" else "subsettedFeature", ref root.2)],
   el s!"{id}_rs" "ReferenceSubsetting" [("owner", ref id), ("referencedFeature", ref target)]]

/-- `a.x`-style operand: a feature chain expression over a reference to `root`. -/
def chain (id root target : String) : List Json :=
  [el id "FeatureChainExpression" [("argument", Json.arr #[ref s!"{id}_r"]), ("targetFeature", ref target)],
   fre s!"{id}_r" root]

/-- An individual `a` with a mass `x` and a port `p` whose definition directs `c` out; a
plain part `b` with `y`; `f = a.x * b.y`; `bind a.p.c = b.y`; a module port whose `value` is
`a.x` and whose `bearer` is `b`; a composite of `a` and `b`. -/
def model : List Json :=
  [el "M" "Package" [("declaredName", Json.str "M"), ("qualifiedName", Json.str "M")],
   named "M__PD" "PortDefinition" "PD" "M" "PD",
   named "M__PD__c" "AttributeUsage" "c" "M__PD" "PD::c" [("direction", Json.str "out")],
   named "M__a" "PartUsage" "a" "M" "a" [("isIndividual", Json.bool true)],
   named "M__a__x" "AttributeUsage" "x" "M__a" "a::x",
   named "M__a__p" "PortUsage" "p" "M__a" "a::p" [("type", Json.arr #[ref "M__PD"])],
   named "M__b" "PartUsage" "b" "M" "b",
   named "M__b__y" "AttributeUsage" "y" "M__b" "b::y",
   -- the formula
   named "M__f" "AttributeUsage" "f" "M" "f" [("value", ref "M__f_v")],
   el "M__f_v" "OperatorExpression" [("operator", Json.str "*"), ("argument", Json.arr #[ref "M__f_v0", ref "M__f_v1"])]]
  ++ chain "M__f_v0" "M__a" "M__a__x" ++ chain "M__f_v1" "M__b" "M__b__y"
  -- the binding: one end a chain through the port, the other a feature
  ++ [el "M__bind" "BindingConnectorAsUsage" [("owner", ref "M"), ("connectorEnd", Json.arr #[ref "M__bind_e0", ref "M__bind_e1"])],
      el "M__bind_e0" "ReferenceUsage" [("owner", ref "M__bind")],
      el "M__bind_e0_rs" "ReferenceSubsetting" [("owner", ref "M__bind_e0"), ("referencedFeature", ref "M__bind_e0_c")],
      el "M__bind_e0_c" "Feature" [("chainingFeature", Json.arr #[ref "M__a", ref "M__a__p", ref "M__PD__c"])],
      el "M__bind_e1" "ReferenceUsage" [("owner", ref "M__bind")],
      el "M__bind_e1_rs" "ReferenceSubsetting" [("owner", ref "M__bind_e1"), ("referencedFeature", ref "M__b__y")],
      -- the module and its port
      named "M__m" "PartUsage" "m" "M" "m",
      el "M__m_mu" "MetadataUsage" [("owner", ref "M__m"), ("type", Json.arr #[ref "K_Module"])],
      named "M__m__q" "PortUsage" "q" "M__m" "m::q"]
  ++ binding "M__m__q" "KP_node" "node" (litStr "M__m__q__node_v" "a.x")
  ++ binding "M__m__q" "KP_kind" "kind" (litStr "M__m__q__kind_v" "mass")
  ++ binding "M__m__q" "KP_dir" "dir" (fre "M__m__q__dir_v" "PD_input")
  ++ refFeature "M__m__q__value" "M__m__q" "M__a__x" ("Redefinition", "KP_value")
  ++ refFeature "M__m__q__bearer" "M__m__q" "M__b" ("Redefinition", "KP_bearer")
  -- the composite
  ++ [named "M__s" "PartUsage" "s" "M" "s",
      el "M__s_mu" "MetadataUsage" [("owner", ref "M__s"), ("type", Json.arr #[ref "K_Composite"])]]
  ++ binding "M__s" "C_sort" "sort" (litStr "M__s__sort_v" "pair")
  ++ refFeature "M__s__whole" "M__s" "M__a" ("Redefinition", "C_whole")
  ++ refFeature "M__s__p0" "M__s" "M__b" ("Subsetting", "C_parts")

def readModel : Except String (PkcModel × Array String) :=
  PropertyKindCalculus.Interchange.ApiJson.read (Json.arr (library ++ model).toArray).compress

def got : PkcModel := match readModel with | .ok (m, _) => m | .error _ => default
def warnings : Array String := match readModel with | .ok (_, w) => w | .error e => #[e]

#guard warnings == #[]
-- the parts, and which is an individual; the module and the composite are not parts
#guard got.parts == [{ name := ⟨"a"⟩, individual := .individual }, { name := ⟨"b"⟩ }]
-- the formula, its operands by model reference
#guard got.formulas == [{ name := ⟨"f"⟩, text := ⟨"a.x * b.y"⟩, operands :=
  [{ path := ⟨"a.x"⟩, part := some ⟨"a"⟩, feature := some ⟨"a::x"⟩ },
   { path := ⟨"b.y"⟩, part := some ⟨"b"⟩, feature := some ⟨"b::y"⟩ }] }]
-- the binding: the end through the port crosses, the other does not
#guard got.links == [⟨.binding,
  { path := ⟨"a.p.c"⟩, part := some ⟨"a"⟩, crossing := .crosses, feature := some ⟨"PD::c"⟩ },
  { path := ⟨"b.y"⟩, part := some ⟨"b"⟩, feature := some ⟨"b::y"⟩ }⟩]
-- the port's value and bearer are references, not node names
#guard got.modules.map (·.ports.map fun p => (p.node, p.value, p.bearer)) == [[(⟨"a.x"⟩, some ⟨"a.x"⟩, some ⟨"b"⟩)]]
#guard got.composites == [{ name := ⟨"s"⟩, sort := ⟨"pair"⟩, whole := ⟨"a"⟩, parts := [⟨"b"⟩] }]
-- `a.x` is `b`'s by the port's statement, so the formula is over one bearer
#guard (Bearers.report got).map (·.render) == ["f = a.x * b.y: accepted: same bearer b"]
-- and without that statement, the declared system holds the two
#guard (Bearers.report { got with modules := [] }).map (·.verdict) == [.sameSystem ⟨"s"⟩ ⟨"pair"⟩]
-- two ports stating different bearers for one feature state none
#guard (Bearers.report { got with modules := got.modules ++ (got.modules.map fun b =>
    { b with ports := b.ports.map fun p => { p with bearer := some ⟨"a"⟩ } }) }).map (·.verdict)
  == [.cannotAdjudicate [.noBearer ⟨"a.x"⟩ (.statedOf [⟨"b"⟩, ⟨"a"⟩])]]
-- a sum is an aggregation over one extensive kind, not over two
def twoKinds : PkcModel :=
  { packageName := ⟨"M"⟩
    modules := [
      { name := ⟨"m"⟩, title := ⟨"m"⟩
        ports := [{ name := ⟨"p"⟩, node := ⟨"n"⟩, kind := ⟨"mass"⟩, dir := .input, value := some ⟨"x"⟩ },
                  { name := ⟨"q"⟩, node := ⟨"o"⟩, kind := ⟨"charge"⟩, dir := .input, value := some ⟨"y"⟩ }]
        aggregations := [{ node := ⟨"n"⟩, cls := .extensive }, { node := ⟨"o"⟩, cls := .extensive }] }] }
#guard Bearers.extensive twoKinds [{ path := ⟨"x"⟩ }, { path := ⟨"x"⟩ }] == .ofOneExtensiveKind
#guard Bearers.extensive twoKinds [{ path := ⟨"x"⟩ }, { path := ⟨"y"⟩ }] == .notOfOne
-- with neither, `b` is not an individual and the model does not say
#guard (Bearers.report { got with modules := [], composites := [] }).map (·.verdict)
  == [.cannotAdjudicate [.notIndividual ⟨"b"⟩]]

-- a model written before a `QuantityRef` listed its redefinitions still reads
#guard ((fromJson? (Json.mkObj [("path", "a.b"), ("crossing", false)]) : Except String QuantityRef).toOption
  == some { path := ⟨"a.b"⟩ })
-- as does one written when crossing, individuality and the shape of a formula were flags
#guard ((fromJson? (Json.mkObj [("path", "a.b"), ("crossing", true)]) : Except String QuantityRef).toOption
  == some { path := ⟨"a.b"⟩, crossing := .crosses })
#guard ((fromJson? (Json.mkObj [("name", "a"), ("individual", true)]) : Except String PartDecl).toOption
  == some { name := ⟨"a"⟩, individual := .individual })
#guard ((fromJson? (Json.mkObj [("name", "f"), ("text", "a + b"), ("sum", true),
    ("operands", Json.arr #[])]) : Except String Formula).toOption
  == some { name := ⟨"f"⟩, text := ⟨"a + b"⟩, shape := .sum })
-- and every name is written as its text
#guard (toJson ({ name := ⟨"a"⟩, individual := .individual } : PartDecl)).compress
  == "{\"individual\":\"individual\",\"name\":\"a\"}"
-- a list of redefinitions that is not one of names is an error, not an empty list
#guard ((fromJson? (Json.mkObj [("path", "a.b"), ("crossing", false), ("redefinitions", toJson [1])])
  : Except String QuantityRef).toOption.isNone)

end PropertyKindCalculus.Tests.Interchange.Bearers

end Blanket
