/-
# `PkcModel` — the neutral interchange form between Lean PKC and the SysML v2 PKC DSL

A PKC model travels between the Lean libraries and a SysML v2 model as one plain record,
`PkcModel`, with a JSON encoding derived field by field. It is the *pivot* of the interchange:

* **Lean → SysML.** `Interchange.Harvest` reads the environment into a `PkcModel`;
  `Interchange.EmitSysml` prints it as a model written in the PKC DSL (`sysml/PKC.sysml`).
* **SysML → Lean.** OpenSysML converts a DSL model to the OMG API element form;
  `Interchange.ApiJson` reads that element list into a `PkcModel`; `Interchange.EmitLean`
  prints a Lean module the kernel re-checks.

The record has three layers, mirroring the libraries: the **kind layer** (kinds of property,
examination principles, specialization, the authored kind algebra, dedicated kinds, units, the
dimension vector and catalogue locators as *metadata*), the **module layer** (metrology
modules — kind-typed ports, the provenance hypergraph, relations, requirements) and the
**tape layer** (computational tape graphs and their matches against a module's hypergraph,
with the carrier rung and platform the match is claimed at).

Nothing here is a proof. Every element may carry *citations* — the Lean declaration it was
harvested from (`source`) and the kernel-checked declarations backing it (`checked`). The
importer verifies a citation names an existing declaration of the expected shape; it never
turns one into a theorem. The evidence tiers of the calculus (derived / gated / attested)
travel with the model as data for the same reason.
-/

module

public import Lean.Data.Json
public import PropertyKindCalculus.SameSystem
public import PropertyKindCalculus.DedicatedKind

@[expose] public section Blanket

namespace PropertyKindCalculus.Interchange

open Lean (ToJson FromJson)
open PropertyKindCalculus.SameSystem (PartName FeaturePath SystemName FormulaName Crossing)

/-! ## Names

A name is of one sort of thing, and its type says which. Each is written in JSON as its
text, so the type costs the interchange form nothing. -/

instance : ToJson PartName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson PartName := ⟨fun j => PartName.mk <$> Lean.fromJson? j⟩
instance : ToJson FeaturePath := ⟨fun n => Lean.toJson n.path⟩
instance : FromJson FeaturePath := ⟨fun j => FeaturePath.mk <$> Lean.fromJson? j⟩
instance : ToJson SystemName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson SystemName := ⟨fun j => SystemName.mk <$> Lean.fromJson? j⟩
instance : ToJson FormulaName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson FormulaName := ⟨fun j => FormulaName.mk <$> Lean.fromJson? j⟩
instance : ToJson SortOfSystem := ⟨fun n => Lean.toJson n.id⟩
instance : FromJson SortOfSystem := ⟨fun j => SortOfSystem.mk <$> Lean.fromJson? j⟩

/-- The name a module declares a port under. -/
structure PortName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString PortName := ⟨(·.name)⟩
instance : ToJson PortName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson PortName := ⟨fun j => PortName.mk <$> Lean.fromJson? j⟩

/-- The name of a node of a module's graph (`Subsystem.mass`): what a port, an introduction
or an aggregation class is stated at. It names no feature of a SysML model. -/
structure NodeName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString NodeName := ⟨(·.name)⟩
instance : ToJson NodeName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson NodeName := ⟨fun j => NodeName.mk <$> Lean.fromJson? j⟩

/-- The name a model declares a kind of property under. -/
structure KindName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString KindName := ⟨(·.name)⟩
instance : ToJson KindName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson KindName := ⟨fun j => KindName.mk <$> Lean.fromJson? j⟩

/-- A reference to a feature of the SysML model: the qualified name of a feature a
definition declares (`Signal::counts`), or the path to one feature of one part
(`southObservatory.rawCounts`). What a port's `value` names. -/
structure FeatureRef where
  ref : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString FeatureRef := ⟨(·.ref)⟩
instance : ToJson FeatureRef := ⟨fun n => Lean.toJson n.ref⟩
instance : FromJson FeatureRef := ⟨fun j => FeatureRef.mk <$> Lean.fromJson? j⟩

/-- A feature path, as a reference to the one feature it reaches. -/
def FeatureRef.ofPath (p : FeaturePath) : FeatureRef := ⟨p.path⟩

/-- The name of a calculation a formula invokes (`Signal`). -/
structure CalculationName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString CalculationName := ⟨(·.name)⟩
instance : ToJson CalculationName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson CalculationName := ⟨fun j => CalculationName.mk <$> Lean.fromJson? j⟩

/-- An expression as the model writes it, for a report to quote. -/
structure ExpressionText where
  text : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString ExpressionText := ⟨(·.text)⟩
instance : ToJson ExpressionText := ⟨fun n => Lean.toJson n.text⟩
instance : FromJson ExpressionText := ⟨fun j => ExpressionText.mk <$> Lean.fromJson? j⟩

/-- The name of a Lean declaration a model cites (`Foo.bar_thm`): the source of an element, a
witness, a hypothesis, a member of a module, an object or a decider. -/
structure DeclName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString DeclName := ⟨(·.name)⟩
instance : ToJson DeclName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson DeclName := ⟨fun j => DeclName.mk <$> Lean.fromJson? j⟩

/-- The statement a model believes a cited declaration has, as Lean writes it. -/
structure StatementText where
  text : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString StatementText := ⟨(·.text)⟩
instance : ToJson StatementText := ⟨fun n => Lean.toJson n.text⟩
instance : FromJson StatementText := ⟨fun j => StatementText.mk <$> Lean.fromJson? j⟩

/-- A base dimension, by its symbol (`L`, `M`, `T`). -/
structure BaseDimension where
  symbol : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString BaseDimension := ⟨(·.symbol)⟩
instance : ToJson BaseDimension := ⟨fun n => Lean.toJson n.symbol⟩
instance : FromJson BaseDimension := ⟨fun j => BaseDimension.mk <$> Lean.fromJson? j⟩

/-- The name a model declares an examination principle under. -/
structure PrincipleName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString PrincipleName := ⟨(·.name)⟩
instance : ToJson PrincipleName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson PrincipleName := ⟨fun j => PrincipleName.mk <$> Lean.fromJson? j⟩

/-- An examination principle's own identity, which a kind names it by. -/
structure PrincipleId where
  id : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString PrincipleId := ⟨(·.id)⟩
instance : ToJson PrincipleId := ⟨fun n => Lean.toJson n.id⟩
instance : FromJson PrincipleId := ⟨fun j => PrincipleId.mk <$> Lean.fromJson? j⟩

/-- A kind's own identity, as against the name a model declares it under. -/
structure KindId where
  id : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString KindId := ⟨(·.id)⟩
instance : ToJson KindId := ⟨fun n => Lean.toJson n.id⟩
instance : FromJson KindId := ⟨fun j => KindId.mk <$> Lean.fromJson? j⟩

/-- The standard a kind is catalogued in (`ISO 80000-4:2019`), by name and version. -/
structure StandardRef where
  ref : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString StandardRef := ⟨(·.ref)⟩
instance : ToJson StandardRef := ⟨fun n => Lean.toJson n.ref⟩
instance : FromJson StandardRef := ⟨fun j => StandardRef.mk <$> Lean.fromJson? j⟩

/-- The item of a standard a kind is (`4-1`). -/
structure CatalogueItem where
  item : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString CatalogueItem := ⟨(·.item)⟩
instance : ToJson CatalogueItem := ⟨fun n => Lean.toJson n.item⟩
instance : FromJson CatalogueItem := ⟨fun j => CatalogueItem.mk <$> Lean.fromJson? j⟩

/-- The symbol a standard writes a quantity of a kind with. -/
structure QuantitySymbol where
  symbol : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString QuantitySymbol := ⟨(·.symbol)⟩
instance : ToJson QuantitySymbol := ⟨fun n => Lean.toJson n.symbol⟩
instance : FromJson QuantitySymbol := ⟨fun j => QuantitySymbol.mk <$> Lean.fromJson? j⟩

/-- The symbol of a measurement unit (`kg`). -/
structure UnitSymbol where
  symbol : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString UnitSymbol := ⟨(·.symbol)⟩
instance : ToJson UnitSymbol := ⟨fun n => Lean.toJson n.symbol⟩
instance : FromJson UnitSymbol := ⟨fun j => UnitSymbol.mk <$> Lean.fromJson? j⟩

/-- The name a model declares a kind-algebra edge under. -/
structure EdgeName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString EdgeName := ⟨(·.name)⟩
instance : ToJson EdgeName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson EdgeName := ⟨fun j => EdgeName.mk <$> Lean.fromJson? j⟩

/-- The name a model declares a dedicated kind under. -/
structure DedicatedName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString DedicatedName := ⟨(·.name)⟩
instance : ToJson DedicatedName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson DedicatedName := ⟨fun j => DedicatedName.mk <$> Lean.fromJson? j⟩

/-- The name a model declares a measurement unit under. -/
structure UnitName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString UnitName := ⟨(·.name)⟩
instance : ToJson UnitName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson UnitName := ⟨fun j => UnitName.mk <$> Lean.fromJson? j⟩

/-- The name a model declares a metrology module under. -/
structure ModuleName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString ModuleName := ⟨(·.name)⟩
instance : ToJson ModuleName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson ModuleName := ⟨fun j => ModuleName.mk <$> Lean.fromJson? j⟩

/-- The title of a module or a requirement, for a reader. -/
structure Title where
  text : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString Title := ⟨(·.text)⟩
instance : ToJson Title := ⟨fun n => Lean.toJson n.text⟩
instance : FromJson Title := ⟨fun j => Title.mk <$> Lean.fromJson? j⟩

/-- Why a node is attested at its kind, as the attestation words it. -/
structure IntroReason where
  text : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString IntroReason := ⟨(·.text)⟩
instance : ToJson IntroReason := ⟨fun n => Lean.toJson n.text⟩
instance : FromJson IntroReason := ⟨fun j => IntroReason.mk <$> Lean.fromJson? j⟩

/-- The use site an occurrence is attributed to. -/
structure SiteName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString SiteName := ⟨(·.name)⟩
instance : ToJson SiteName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson SiteName := ⟨fun j => SiteName.mk <$> Lean.fromJson? j⟩

/-- A rung of the carrier ladder (`real`, `fp32`). -/
structure RungName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString RungName := ⟨(·.name)⟩
instance : ToJson RungName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson RungName := ⟨fun j => RungName.mk <$> Lean.fromJson? j⟩

/-- The platform that realizes a rung. -/
structure PlatformName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString PlatformName := ⟨(·.name)⟩
instance : ToJson PlatformName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson PlatformName := ⟨fun j => PlatformName.mk <$> Lean.fromJson? j⟩

/-- The name a model declares a relation between two modules under. -/
structure RelationName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString RelationName := ⟨(·.name)⟩
instance : ToJson RelationName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson RelationName := ⟨fun j => RelationName.mk <$> Lean.fromJson? j⟩

/-- What a relation claims, in words. -/
structure ClaimText where
  text : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString ClaimText := ⟨(·.text)⟩
instance : ToJson ClaimText := ⟨fun n => Lean.toJson n.text⟩
instance : FromJson ClaimText := ⟨fun j => ClaimText.mk <$> Lean.fromJson? j⟩

/-- The name a model declares a requirement under. -/
structure RequirementName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString RequirementName := ⟨(·.name)⟩
instance : ToJson RequirementName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson RequirementName := ⟨fun j => RequirementName.mk <$> Lean.fromJson? j⟩

/-- The statement of a requirement, in words. -/
structure RequirementText where
  text : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString RequirementText := ⟨(·.text)⟩
instance : ToJson RequirementText := ⟨fun n => Lean.toJson n.text⟩
instance : FromJson RequirementText := ⟨fun j => RequirementText.mk <$> Lean.fromJson? j⟩

/-- The name a model declares a tape under. -/
structure TapeName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString TapeName := ⟨(·.name)⟩
instance : ToJson TapeName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson TapeName := ⟨fun j => TapeName.mk <$> Lean.fromJson? j⟩

/-- The name of a vertex of a tape. -/
structure VertexName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString VertexName := ⟨(·.name)⟩
instance : ToJson VertexName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson VertexName := ⟨fun j => VertexName.mk <$> Lean.fromJson? j⟩

/-- The name a model declares a tape match under. -/
structure MatchName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString MatchName := ⟨(·.name)⟩
instance : ToJson MatchName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson MatchName := ⟨fun j => MatchName.mk <$> Lean.fromJson? j⟩

/-- The name of the SysML package a model is. -/
structure PackageName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString PackageName := ⟨(·.name)⟩
instance : ToJson PackageName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson PackageName := ⟨fun j => PackageName.mk <$> Lean.fromJson? j⟩

/-- A model's documentation, in words. -/
structure DocText where
  text : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString DocText := ⟨(·.text)⟩
instance : ToJson DocText := ⟨fun n => Lean.toJson n.text⟩
instance : FromJson DocText := ⟨fun j => DocText.mk <$> Lean.fromJson? j⟩

/-- The name of any element a model declares, of whatever sort: what duplicate checks and
citation reports name an element by. -/
structure ElementName where
  name : String
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : ToString ElementName := ⟨(·.name)⟩
instance : ToJson ElementName := ⟨fun n => Lean.toJson n.name⟩
instance : FromJson ElementName := ⟨fun j => ElementName.mk <$> Lean.fromJson? j⟩

instance : ToJson Component := ⟨fun c => Lean.toJson c.id⟩
instance : FromJson Component := ⟨fun j => Component.mk <$> Lean.fromJson? j⟩

/-- A citation of a kernel-checked declaration: its name and, optionally, the statement the
author believes it has (checked against the environment on import, never trusted). -/
structure Checked where
  decl : DeclName
  statement : Option StatementText := none
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-! ## The kind layer -/

/-- The operator-based scale stratification of a kind of property (Dybkær Ch. 12). -/
inductive Scale where
  | nominal | ordinal | interval | ratio
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- One base-dimension exponent of a dimension vector, as a rational `num/den`. -/
structure DimExponent where
  base : BaseDimension
  num : Int
  den : Nat := 1
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- An examination principle — what individuates a species within a genus. -/
structure Principle where
  name : PrincipleName
  id : PrincipleId
  source : Option DeclName := none
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A kind of property. `name` is the identifier the model declares it under (the SysML
element name / the Lean constant's last component); `id` is the kind's own identity string.
`specializes` lists the names of the kinds it directly specializes. The dimension vector and
the catalogue locators are metadata the dimension and ISO 80000 layers attach; they are not
the kind's identity. -/
structure Kind where
  name : KindName
  id : KindId
  scale : Scale
  principle : Option PrincipleName := none
  specializes : List KindName := []
  dimension : List DimExponent := []
  standardRef : Option StandardRef := none
  catalogueItem : Option CatalogueItem := none
  symbol : Option QuantitySymbol := none
  coherentUnit : Option UnitSymbol := none
  source : Option DeclName := none
  checked : List Checked := []
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- The witness families of the kind algebra, as they are authored. -/
inductive EdgeKind where
  | product | quotient | reciprocal | power | realPower | transcendental | reference | difference
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- **How a kind-algebra edge is authored.** -/
inductive EdgeForm where
  /-- A witness `Prop` between the kinds. -/
  | witness
  /-- A `KindMul`/`KindDiv` table registration. -/
  | table
deriving Repr, BEq, DecidableEq, Inhabited

instance : ToJson EdgeForm := ⟨fun | .witness => "witness" | .table => "table"⟩
/-- A model written when this was a flag reads `true` as `table`. -/
instance : FromJson EdgeForm where
  fromJson?
    | .str "table" | .bool true => pure .table
    | .str "witness" | .bool false => pure .witness
    | j => throw s!"expected 'witness' or 'table', got {j.compress}"

/-- One authored kind-algebra edge: the family, its operand kinds in the order the family
reads them, and the result kind (absent for `difference`, which stays at its kind). `form`
says whether it is a `KindMul`/`KindDiv` registration or a witness `Prop`; `power` carries its
rational exponent. -/
structure Edge where
  name : EdgeName
  kind : EdgeKind
  operands : List KindName
  result : Option KindName := none
  form : EdgeForm := .witness
  powerNum : Option Int := none
  powerDen : Option Nat := none
  source : Option DeclName := none
  checked : List Checked := []
deriving Repr, BEq, Inhabited, ToJson

/-- A model written when the form was the flag `table` states it under that name; one that
states neither is a witness. -/
instance : FromJson Edge where
  fromJson? j := do
    let name ← j.getObjValAs? EdgeName "name"
    let kind ← j.getObjValAs? EdgeKind "kind"
    let operands ← j.getObjValAs? (List KindName) "operands"
    let result ← j.getObjValAs? (Option KindName) "result"
    let form ← match j.getObjVal? "form", j.getObjVal? "table" with
      | .ok v, _ | .error _, .ok v => Lean.fromJson? v
      | .error _, .error _ => pure EdgeForm.witness
    let powerNum ← j.getObjValAs? (Option Int) "powerNum"
    let powerDen ← j.getObjValAs? (Option Nat) "powerDen"
    let source ← j.getObjValAs? (Option DeclName) "source"
    let checked ← match j.getObjVal? "checked" with
      | .ok v => Lean.fromJson? v
      | .error _ => pure ([] : List Checked)
    pure { name, kind, operands, result, form, powerNum, powerDen, source, checked }

/-- A kind dedicated to a component of a sort of system. -/
structure Dedicated where
  name : DedicatedName
  sort : SortOfSystem
  component : Component
  kind : KindName
  source : Option DeclName := none
deriving Repr, BEq, ToJson, FromJson

/-- A measurement unit of a kind, by symbol. -/
structure MetrologicalUnit where
  name : UnitName
  kind : KindName
  symbol : UnitSymbol
  source : Option DeclName := none
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-! ## The module layer -/

/-- The role of a port in a module's signature. -/
inductive PortDir where
  | input | config | param | output | conditional
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- The evidence tier that introduces a node at a kind. -/
inductive IntroTier where
  | derived | gated | attested
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- The hyperedge families of the provenance hypergraph. -/
inductive EdgeFamily where
  | product | quotient | reciprocal | transcendental | power | realPower | reference
  | additive | tableMul | tableDiv | copy | step | select
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- Which side of a relation a boundary is: the model computed, or its specification. -/
inductive BoundaryRole where
  | model | specification
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- The declared mereology of a produced port under a carving of a batch axis. -/
inductive AggregationKind where
  | extensive | quasiExtensive | conditionallyExtensive | intensive | wholeProper | countKeyed
  | extensiveAbout | interfaceLicensed
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- What a relation claims between two boundaries. -/
inductive RelationKind where
  | inverts | refines | equals | boundedBy
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- How a relation's claim transfers to a rung of the carrier ladder. -/
inductive TransferKind where
  | exact | nonneg | restated
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- Whether a requirement is discharged by proof or by empirical evidence. -/
inductive RequirementKind where
  | provable | empirical
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- The objects a requirement quantifies over — `Provenance.RequirementScope` with its names
rendered. In the DSL it is the optional `scope` string binding: `ReqScope.render` prints it and
`ReqScope.parse` reads it back, the one place the binding's syntax lives. -/
inductive ReqScope where
  | all
  | sort (sort : DeclName)
  | objects (objects : List DeclName)
  | decided (decider : DeclName)
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- The `scope` binding: `sort S`, `objects A, B` or `decided D`; absent for `.all`. -/
def ReqScope.render : ReqScope → Option String
  | .all => none
  | .sort s => some s!"sort {s}"
  | .objects os => some ("objects " ++ String.intercalate ", " (os.map (·.name)))
  | .decided d => some s!"decided {d}"

/-- The names of an `objects` binding: split on `, ` outside `«…»`, Lean's own escape for a name
that contains such characters (`Name.toString` prints `«Sensor, west»`), so it stays one object. -/
def ReqScope.splitObjects (s : String) : List String :=
  if s.isEmpty then [] else go s.toList 0 [] []
where
  go : List Char → Nat → List Char → List String → List String
    | [], _, cur, acc => (String.ofList cur.reverse :: acc).reverse
    | ',' :: ' ' :: cs, 0, cur, acc => go cs 0 [] (String.ofList cur.reverse :: acc)
    | '«' :: cs, depth, cur, acc => go cs (depth + 1) ('«' :: cur) acc
    | '»' :: cs, depth, cur, acc => go cs (depth - 1) ('»' :: cur) acc
    | c :: cs, depth, cur, acc => go cs depth (c :: cur) acc

/-- The scope a `scope` binding denotes: absent is `.all`; a string in none of the three forms
`render` prints is an error, never silently the widest scope. -/
def ReqScope.parse : Option String → Except String ReqScope
  | none => pure .all
  | some s =>
    let after (prefix_ : String) : Option String :=
      if s.startsWith prefix_ then some (s.drop prefix_.length).toString else none
    if let some n := after "sort " then pure (.sort ⟨n⟩)
    else if let some d := after "decided " then pure (.decided ⟨d⟩)
    else if let some os := after "objects " then pure (.objects ((ReqScope.splitObjects os).map DeclName.mk))
    else throw s!"unknown scope '{s}' (expected `sort S`, `objects A, B` or `decided D`)"

/-- A kind-typed port: the node, the kind the signature states, and its role. `value` is the
model feature whose values the port types, by reference (a qualified name, or a feature
path); `bearer` the part the model states that quantity to be a quantity of. -/
structure Port where
  name : PortName
  node : NodeName
  kind : KindName
  dir : PortDir
  value : Option FeatureRef := none
  bearer : Option PartName := none
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A node introduced at a kind by an evidence tier. -/
structure Intro where
  node : NodeName
  kind : KindName
  tier : IntroTier
  reason : Option IntroReason := none
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- One operand of a hyperedge occurrence. -/
structure Operand where
  node : NodeName
  kind : KindName
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- One hyperedge of the provenance hypergraph, attributed to its use site. -/
structure Occurrence where
  family : EdgeFamily
  operands : List Operand
  result : NodeName
  resultKind : KindName
  site : SiteName
  op : Option DeclName := none
  member : Option DeclName := none
  inst : Option Nat := none
  arity : Option Nat := none
  powerNum : Option Int := none
  powerDen : Option Nat := none
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A produced port's aggregation class, with the declaration that witnesses it. -/
structure Aggregation where
  node : NodeName
  cls : AggregationKind
  witness : Option DeclName := none
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A node with the declaration that decides which exit it takes. Written in JSON as the
pair `[node, decider]`. -/
structure Decider where
  node : NodeName
  decider : DeclName
deriving Repr, BEq, Inhabited

instance : ToJson Decider := ⟨fun d => Lean.toJson (d.node, d.decider)⟩
instance : FromJson Decider := ⟨fun j => (fun (p : NodeName × DeclName) => ⟨p.1, p.2⟩) <$> Lean.fromJson? j⟩

/-- A node with the declaration that supplies it. Written in JSON as the pair
`[node, supplier]`. -/
structure Supplier where
  node : NodeName
  supplier : DeclName
deriving Repr, BEq, Inhabited

instance : ToJson Supplier := ⟨fun d => Lean.toJson (d.node, d.supplier)⟩
instance : FromJson Supplier := ⟨fun j => (fun (p : NodeName × DeclName) => ⟨p.1, p.2⟩) <$> Lean.fromJson? j⟩

/-- **Does a module state its hypergraph?** -/
inductive Wiring where
  /-- `intros` and `occurrences` are the module's wiring, and the wiring verdicts
  (`wellFormed`, `agrees`, and `accepts` for a match against it) are asked for. -/
  | stated
  /-- The wiring is not stated: the contract is data only. -/
  | unstated
deriving Repr, BEq, DecidableEq, Inhabited

instance : ToJson Wiring := ⟨fun | .stated => "stated" | .unstated => "unstated"⟩
/-- A model written when this was a flag reads `true` as `stated`. -/
instance : FromJson Wiring where
  fromJson?
    | .str "stated" | .bool true => pure .stated
    | .str "unstated" | .bool false => pure .unstated
    | j => throw s!"expected 'stated' or 'unstated', got {j.compress}"

/-- A metrology module: the declared boundary (`Provenance.Contract`) and the provenance
hypergraph the assembly computed for it. -/
structure MetrologyModule where
  name : ModuleName
  title : Title
  members : List DeclName := []
  ports : List Port := []
  exits : List NodeName := []
  deciders : List Decider := []
  aggregations : List Aggregation := []
  suppliers : List Supplier := []
  role : BoundaryRole := .model
  /-- Whether the model states this module's hypergraph: `intros` and `occurrences` are then
  its wiring, not an absence of data. -/
  hypergraph : Wiring := .unstated
  intros : List Intro := []
  occurrences : List Occurrence := []
  source : Option DeclName := none
  checked : List Checked := []
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- How a relation's claim holds at one rung of the carrier ladder. -/
structure License where
  rung : RungName
  transfer : TransferKind
  witness : DeclName
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- The spec edge between two boundaries, with its theorem witness. -/
structure Relation where
  name : RelationName
  left : ModuleName
  right : ModuleName
  kind : RelationKind
  witness : DeclName
  claim : Option ClaimText := none
  tolerance : Option DeclName := none
  hypotheses : List DeclName := []
  licenses : List License := []
  wellPosed : Option DeclName := none
  domain : Option DeclName := none
  ambiguity : Option DeclName := none
  source : Option DeclName := none
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- What a module's quantities must satisfy, with the evidence by which it is met. -/
structure Requirement where
  name : RequirementName
  title : Title
  statement : RequirementText
  kind : RequirementKind
  governs : ModuleName
  port : Option NodeName := none
  scope : ReqScope := .all
  witness : Option DeclName := none
  spotChecks : List DeclName := []
  absent : Option DeclName := none
  referents : List DeclName := []
  source : Option DeclName := none
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-! ## The tape layer -/

/-- A tape node once its value and backward rule are forgotten: its name and parents. -/
structure TapeVertex where
  name : Option VertexName := none
  parents : List Nat := []
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A computational tape graph: vertices in build order, every parent before its child. -/
structure Tape where
  name : TapeName
  vertices : List TapeVertex
  source : Option DeclName := none
  checked : List Checked := []
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- The tape vertices a hypergraph node is realized by. -/
structure NodeComponents where
  node : NodeName
  vertices : List Nat
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- An occurrence realized by a tape subgraph: its index and the interior vertices. -/
structure Realized where
  occ : Nat
  interior : List Nat := []
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- The rung of the carrier ladder a module runs at, and the platform realizing it. -/
structure Carrier where
  rung : RungName
  platform : Option PlatformName := none
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- The component table and realized occurrences relating a module's hypergraph to a tape. -/
structure TapeMatch where
  name : MatchName
  moduleName : ModuleName
  tape : TapeName
  components : List NodeComponents := []
  realized : List Realized := []
  carrier : Option Carrier := none
  source : Option DeclName := none
  checked : List Checked := []
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-! ## The bearer layer

What the same-system rule (`PropertyKindCalculus.SameSystem`) needs of a SysML model, and
what only a SysML model has: its parts and which of them are individuals, the systems it
declares, the features its flows, bindings and connections relate, and its formulas with the
features they are over. None of it is harvested from Lean. -/

/-- **Is a part declared an individual?** -/
inductive Individuality where
  /-- An `individual part`: one thing, distinct from every other individual. -/
  | individual
  /-- A part usage that is not an individual. -/
  | usage
deriving Repr, BEq, DecidableEq, Inhabited

/-- Written by name. A model written when this was a flag reads `true` as `individual`. -/
instance : ToJson Individuality := ⟨fun | .individual => "individual" | .usage => "usage"⟩
instance : FromJson Individuality where
  fromJson?
    | .str "individual" | .bool true => pure .individual
    | .str "usage" | .bool false => pure .usage
    | j => throw s!"expected 'individual' or 'usage', got {j.compress}"

instance : ToJson Crossing := ⟨fun | .crosses => "crosses" | .stays => "stays"⟩
/-- A model written when this was a flag reads `true` as `crosses`. -/
instance : FromJson Crossing where
  fromJson?
    | .str "crosses" | .bool true => pure .crosses
    | .str "stays" | .bool false => pure .stays
    | j => throw s!"expected 'crosses' or 'stays', got {j.compress}"

/-- **The shape of a formula's expression**, as far as the rule asks. -/
inductive ExpressionShape where
  /-- Nothing but additions of features. -/
  | sum
  /-- Anything else. -/
  | other
deriving Repr, BEq, DecidableEq, Inhabited

instance : ToJson ExpressionShape := ⟨fun | .sum => "sum" | .other => "other"⟩
/-- A model written when this was a flag reads `true` as `sum`. -/
instance : FromJson ExpressionShape where
  fromJson?
    | .str "sum" | .bool true => pure .sum
    | .str "other" | .bool false => pure .other
    | j => throw s!"expected 'sum' or 'other', got {j.compress}"

/-- A part of the model, and whether it is declared an individual. -/
structure PartDecl where
  name : PartName
  individual : Individuality := .usage
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A system declared as one: a whole and its listed parts under a sort of system. -/
structure CompositeDecl where
  name : SystemName
  sort : SortOfSystem
  whole : PartName
  parts : List PartName := []
deriving Repr, BEq, ToJson, FromJson

/-- A feature of the model as a formula or a link reaches it: its path, the part it is
reached through (the innermost individual on the path, else the first part), whether it
crosses an interface (a feature of a port, or a directed one), the feature of a
definition it is, which is what a port's `value` names, and the redefinitions of that
feature in definitions it is reached by (`BigTank::volume` for a `BigTank`'s volume). -/
structure QuantityRef where
  path : FeaturePath
  part : Option PartName := none
  crossing : Crossing := .stays
  feature : Option FeatureRef := none
  redefinitions : List FeatureRef := []
deriving Repr, BEq, Inhabited, ToJson

/-- A model written before `redefinitions` existed has none to state. -/
instance : FromJson QuantityRef where
  fromJson? j := do
    let path ← j.getObjValAs? FeaturePath "path"
    let part ← j.getObjValAs? (Option PartName) "part"
    let crossing ← j.getObjValAs? Crossing "crossing"
    let feature ← j.getObjValAs? (Option FeatureRef) "feature"
    let redefinitions ← match j.getObjVal? "redefinitions" with
      | .ok v => Lean.fromJson? v
      | .error _ => pure ([] : List FeatureRef)
    pure { path, part, crossing, feature, redefinitions }

/-- What relates two features so that a bearer travels between them. -/
inductive LinkKind where
  | flow | binding | connection
deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

/-- Two features related by a flow, a binding or a connection. -/
structure Link where
  kind : LinkKind
  source : QuantityRef
  target : QuantityRef
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A formula: a feature whose value is computed from other features. `function` is the
calculation it invokes, if it is an invocation; `shape` says whether it is nothing but
additions; `text` is the expression as the model writes it. -/
structure Formula where
  name : FormulaName
  text : ExpressionText
  function : Option CalculationName := none
  shape : ExpressionShape := .other
  operands : List QuantityRef := []
deriving Repr, BEq, Inhabited, ToJson

/-- A model written when the shape was the flag `sum` states it under that name. -/
instance : FromJson Formula where
  fromJson? j := do
    let name ← j.getObjValAs? FormulaName "name"
    let text ← j.getObjValAs? ExpressionText "text"
    let function ← j.getObjValAs? (Option CalculationName) "function"
    let shape ← match j.getObjVal? "shape" with
      | .ok v => Lean.fromJson? v
      | .error _ => j.getObjValAs? ExpressionShape "sum"
    let operands ← j.getObjValAs? (List QuantityRef) "operands"
    pure { name, text, function, shape, operands }

/-! ## The model -/

/-- A PKC model in its neutral interchange form. `packageName` names the SysML package the
model is (or is emitted as); `imports` the PKC DSL packages it opens. -/
structure PkcModel where
  packageName : PackageName
  doc : Option DocText := none
  principles : List Principle := []
  kinds : List Kind := []
  edges : List Edge := []
  dedicated : List Dedicated := []
  units : List MetrologicalUnit := []
  modules : List MetrologyModule := []
  relations : List Relation := []
  requirements : List Requirement := []
  tapes : List Tape := []
  tapeMatches : List TapeMatch := []
  parts : List PartDecl := []
  composites : List CompositeDecl := []
  links : List Link := []
  formulas : List Formula := []
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- The model's JSON text. -/
def PkcModel.toJsonString (m : PkcModel) : String := (Lean.toJson m).pretty

/-- Parse a model from JSON text. -/
def PkcModel.ofJsonString (s : String) : Except String PkcModel := do
  let j ← Lean.Json.parse s
  Lean.fromJson? j

/-- Look a kind up by the name it is declared under. -/
def PkcModel.kind? (m : PkcModel) (name : KindName) : Option Kind :=
  m.kinds.find? (·.name == name)

/-- The identifiers a model declares, in declaration order, for duplicate checks. -/
def PkcModel.names (m : PkcModel) : List ElementName :=
  m.principles.map (⟨·.name.name⟩) ++ m.kinds.map (⟨·.name.name⟩) ++ m.edges.map (⟨·.name.name⟩)
    ++ m.dedicated.map (⟨·.name.name⟩) ++ m.units.map (⟨·.name.name⟩) ++ m.modules.map (⟨·.name.name⟩)
    ++ m.relations.map (⟨·.name.name⟩) ++ m.requirements.map (⟨·.name.name⟩) ++ m.tapes.map (⟨·.name.name⟩)
    ++ m.tapeMatches.map (⟨·.name.name⟩) ++ m.composites.map (⟨·.name.name⟩)

end PropertyKindCalculus.Interchange

end Blanket
