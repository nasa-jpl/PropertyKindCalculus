/-
# `ApiJson` — read a PKC DSL model from OpenSysML's API element form

The SysML → Lean half of the interchange begins here. `sysml -convert api-json PKC.sysml
Model.sysml` writes the model as the OMG SysML v2 API's element list — one JSON object per
element, with `@id`, `@type` and the metamodel's properties as identifier references. This
module reads that list into a `PkcModel`, by the DSL's conventions:

* a **keyworded usage** is an element owning a `MetadataUsage` whose type is one of the DSL's
  semantic-metadata definitions; the definition's short name (`kind`, `product`, `module`, …)
  is the keyword;
* a **binding** `:>> f = v` is an owned feature with a `Redefinition`; its root — the feature
  of the DSL library it ultimately redefines, found by following `redefinedFeature` until an
  element of `PKC::…` — names the field, and its `FeatureValue` holds the value;
* a **nested record** `attribute x :> list { … }` is an owned feature with a `Subsetting` of a
  DSL list feature; a `#kind`'s subsetting of another `#kind` is specialization;
* a **connection**'s `connectorEnd`s each carry a `ReferenceSubsetting` to the element they
  bind, in the order of the connection definition's ends.

The **bearer layer** is read from the model's own SysML, which carries no keyword: its part
usages (and which are individuals), its flows, bindings, interfaces and connections as links
between features, and every feature whose value is an invocation or an operator expression
as a formula over the features it references. A reference is a model reference throughout:
an expression's `referent` and `targetFeature`, a connector end's `chainingFeature`s, a
port's `value` and `bearer` by `ReferenceSubsetting`.

Values are literals, sequences (`OperatorExpression` `,`) and feature references (an
enumeration literal, a kind). Nothing is evaluated: the reader is a pure function of the
element list, and what it cannot place is reported, not dropped.
-/

module

public import Lean.Data.Json
public import PropertyKindCalculus.Interchange.Model

@[expose] public section Blanket

namespace PropertyKindCalculus.Interchange.ApiJson

open Lean (Json)
open PropertyKindCalculus.SameSystem (PartName)
open PropertyKindCalculus.Interchange

/-- The properties of an API element this reader uses. Identifier references are kept as
the referenced `@id`. -/
structure Element where
  id : String
  type : String
  name : Option String := none
  shortName : Option String := none
  qualifiedName : Option String := none
  owner : Option String := none
  redefinedFeature : Option String := none
  subsettedFeature : Option String := none
  referencedFeature : Option String := none
  referent : Option String := none
  typeIds : List String := []
  directedFeatures : List String := []
  value : Option String := none
  connectorEnds : List String := []
  operator : Option String := none
  literalStr : Option String := none
  literalInt : Option Int := none
  literalBool : Option Bool := none
  isDefault : Bool := false
  isIndividual : Bool := false
  direction : Option String := none
  chainingFeatures : List String := []
  arguments : List String := []
  function : Option String := none
  targetFeature : Option String := none
deriving Repr, Inhabited

/-- A value as the DSL binds it. -/
inductive Val where
  | str (s : String)
  | int (n : Int)
  | bool (b : Bool)
  | ref (qualifiedName : String)
  | list (vs : List Val)
deriving Repr, BEq, Inhabited

/-- The indexed element list. -/
structure Doc where
  elements : Array Element
  byId : Std.HashMap String Element
  children : Std.HashMap String (Array String)

abbrev ReadM := ExceptT String (StateM (Array String))

/-- Record a warning — an element the reader could not place — without failing. -/
def warn (msg : String) : ReadM Unit := modify (·.push msg)

/-! ## Decoding the element list -/

def getStr? (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

def getId? (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok o => getStr? o "@id"
  | _ => none

def getIds (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList.filterMap fun o => getStr? o "@id"
  | _ => []

def decodeElement (j : Json) : Option Element := do
  let id ← getStr? j "@id"
  let type ← getStr? j "@type"
  let literalInt := match j.getObjVal? "value" with
    | .ok (.num n) => if n.exponent == 0 then some n.mantissa else none
    | _ => none
  let literalBool := match j.getObjVal? "value" with
    | .ok (.bool b) => some b
    | _ => none
  return { id, type, name := getStr? j "declaredName", shortName := getStr? j "declaredShortName",
           qualifiedName := getStr? j "qualifiedName", owner := getId? j "owner",
           redefinedFeature := getId? j "redefinedFeature", subsettedFeature := getId? j "subsettedFeature",
           referencedFeature := getId? j "referencedFeature", referent := getId? j "referent",
           typeIds := getIds j "type", directedFeatures := getIds j "directedFeature", value := getId? j "value", connectorEnds := getIds j "connectorEnd",
           operator := getStr? j "operator",
           literalStr := if type == "LiteralString" then getStr? j "value" else none,
           literalInt, literalBool,
           isDefault := (match j.getObjVal? "isDefault" with | .ok (.bool b) => b | _ => false),
           isIndividual := (match j.getObjVal? "isIndividual" with | .ok (.bool b) => b | _ => false),
           direction := getStr? j "direction", chainingFeatures := getIds j "chainingFeature",
           arguments := getIds j "argument", function := getId? j "function",
           targetFeature := getId? j "targetFeature" }

/-- Index an element list: by id, and each element's owned elements in file order. -/
def Doc.ofJson (j : Json) : Except String Doc := do
  let .arr arr := j | throw "expected the API element list (a JSON array)"
  let elements := arr.filterMap decodeElement
  let byId := elements.foldl (init := {}) fun m e => m.insert e.id e
  let children := elements.foldl (init := ({} : Std.HashMap String (Array String))) fun m e =>
    match e.owner with
    | some o => m.alter o fun | some cs => some (cs.push e.id) | none => some #[e.id]
    | none => m
  return { elements, byId, children }

/-! ## Navigating -/

def Doc.get? (d : Doc) (id : String) : Option Element := d.byId[id]?

def Doc.kids (d : Doc) (id : String) : List Element :=
  (d.children.getD id #[]).toList.filterMap d.get?

/-- Is the element part of the DSL library rather than the model? -/
def Element.isLibrary (e : Element) : Bool :=
  (e.qualifiedName.getD "").startsWith "PKC::"

/-- The DSL feature a model feature ultimately redefines, by name. -/
partial def Doc.rootName? (d : Doc) (e : Element) (fuel : Nat := 64) : Option String :=
  if fuel == 0 then none
  else if e.isLibrary then e.name
  else match ((d.kids e.id).find? (·.type == "Redefinition") >>= (·.redefinedFeature) >>= d.get?) with
    | some target => d.rootName? target (fuel - 1)
    | none => none

/-- The value of an expression element. -/
partial def Doc.val? (d : Doc) (e : Element) : Option Val :=
  match e.type with
  | "LiteralString" => e.literalStr.map .str
  | "LiteralInteger" => e.literalInt.map .int
  | "LiteralRational" => e.literalInt.map .int
  | "LiteralBoolean" => e.literalBool.map .bool
  | "FeatureReferenceExpression" =>
    e.referent >>= d.get? >>= fun r => some (.ref (r.qualifiedName.getD (r.name.getD r.id)))
  | "OperatorExpression" =>
    let args := (d.kids e.id).filterMap fun p =>
      if p.type != "Feature" then none else
      let v := p.value <|> ((d.kids p.id).find? (·.type == "FeatureValue") >>= (·.value))
      v >>= d.get? >>= d.val?
    match e.operator, args with
    | some ",", _ => some (.list args)
    | some "-", [.int n] => some (.int (-n))
    | some "+", [.int n] => some (.int n)
    | _, _ => none
  | "NullExpression" => some (.list [])
  | _ => none

/-- The bound value of a feature element (`:>> f = v`, or the `value` of an end). -/
def Doc.valueOf? (d : Doc) (e : Element) : Option Val :=
  e.value >>= d.get? >>= d.val?

/-- The bindings of a usage: root field name ↦ value, for each owned redefining feature. -/
def Doc.bindings (d : Doc) (e : Element) : List (String × Val) :=
  (d.kids e.id).filterMap fun f =>
    if f.type == "MetadataUsage" then none else
    match d.rootName? f, d.valueOf? f with
    | some root, some v => some (root, v)
    | _, _ => none

/-- The nested records of a usage: the DSL list feature each owned subsetting feature
subsets, with the feature. -/
def Doc.nested (d : Doc) (e : Element) : List (String × Element) :=
  (d.kids e.id).filterMap fun f =>
    let target := (d.kids f.id).find? (·.type == "Subsetting") >>= (·.subsettedFeature) >>= d.get?
    match target with
    | some t => if t.isLibrary then t.name.map (·, f) else none
    | none =>
      -- `attribute :>> carrier { … }`: a redefining feature with a body and no value
      if f.value.isNone && f.type == "AttributeUsage" then d.rootName? f |>.map (·, f) else none

/-- Is the element a relationship or annotation rather than a model element? -/
def Element.isStructural (e : Element) : Bool :=
  e.type.endsWith "Membership" || e.type.endsWith "Import" || e.type == "Documentation"
    || e.type == "Comment" || e.type == "TextualRepresentation"

/-- The model elements a usage subsets — `#kind width :> length`'s `length`. -/
def Doc.subsetsModel (d : Doc) (e : Element) : List String :=
  (d.kids e.id).filterMap fun r =>
    if r.type != "Subsetting" then none else
    r.subsettedFeature >>= d.get? >>= fun t => if t.isLibrary then none else t.name

/-- The DSL keyword of a usage, from its semantic-metadata annotation. -/
def Doc.keyword? (d : Doc) (e : Element) : Option String :=
  (d.kids e.id).findSome? fun m =>
    if m.type != "MetadataUsage" then none else
    m.typeIds.head? >>= d.get? >>= fun t =>
      if t.isLibrary then t.shortName else none

/-- The `@Source` / `@Checked` citations of a usage. -/
def Doc.citations (d : Doc) (e : Element) : Option DeclName × List Checked :=
  (d.kids e.id).foldl (init := (none, [])) fun (src, chk) m =>
    if m.type != "MetadataUsage" then (src, chk) else
    match m.typeIds.head? >>= d.get? >>= (·.name) with
    | some "Source" =>
      match d.bindings m |>.lookup "decl" with
      | some (.str s) => (some ⟨s⟩, chk)
      | _ => (src, chk)
    | some "Checked" =>
      let b := d.bindings m
      match b.lookup "decl" with
      | some (.str s) =>
        let st := match b.lookup "statement" with | some (.str t) => some (StatementText.mk t) | _ => none
        (src, chk ++ [{ decl := ⟨s⟩, statement := st }])
      | _ => (src, chk)
    | _ => (src, chk)

/-- The elements bound by a connection's ends, in end order. -/
def Doc.ends (d : Doc) (e : Element) : List String :=
  e.connectorEnds.filterMap fun id =>
    d.get? id >>= fun en =>
      (d.kids en.id).findSome? fun r =>
        if r.type == "ReferenceSubsetting" then r.referencedFeature >>= d.get? >>= (·.name) else none

/-! ## Reading values -/

def lastSegment (q : String) : String :=
  match q.splitOn "::" |>.getLast? with
  | some s => s
  | none => q

def asStr : Val → Option String
  | .str s => some s
  | .ref q => some (lastSegment q)
  | _ => none

def asNat : Val → Option Nat
  | .int n => if n ≥ 0 then some n.toNat else none
  | _ => none

def asInt : Val → Option Int
  | .int n => some n
  | _ => none

def asBool : Val → Option Bool
  | .bool b => some b
  | _ => none

def asStrs : Val → List String
  | .list vs => vs.filterMap asStr
  | v => (asStr v).toList

def asNats : Val → List Nat
  | .list vs => vs.filterMap asNat
  | v => (asNat v).toList

def strField (b : List (String × Val)) (k : String) : Option String := b.lookup k >>= asStr
def natField (b : List (String × Val)) (k : String) : Option Nat := b.lookup k >>= asNat
def intField (b : List (String × Val)) (k : String) : Option Int := b.lookup k >>= asInt
def strsField (b : List (String × Val)) (k : String) : List String :=
  (b.lookup k).map asStrs |>.getD []

def need (b : List (String × Val)) (k : String) (ctx : String) : ReadM String :=
  match strField b k with
  | some s => pure s
  | none => throw s!"{ctx}: missing '{k}'"

def scaleOf (s : String) : ReadM Scale :=
  match s with
  | "nominal" => pure .nominal | "ordinal" => pure .ordinal
  | "interval" => pure .interval | "ratio" => pure .ratio
  | _ => throw s!"unknown scale type '{s}'"

def portDirOf : String → Option PortDir
  | "input" => some .input | "config" => some .config | "param" => some .param
  | "output" => some .output | "conditional" => some .conditional | _ => none

def tierOf : String → Option IntroTier
  | "derived" => some .derived | "gated" => some .gated | "attested" => some .attested | _ => none

def familyOf : String → Option EdgeFamily
  | "product" => some .product | "quotient" => some .quotient | "reciprocal" => some .reciprocal
  | "transcendental" => some .transcendental | "power" => some .power
  | "realPower" => some .realPower | "reference" => some .reference
  | "additive" => some .additive | "tableMul" => some .tableMul | "tableDiv" => some .tableDiv
  | "copy" => some .copy | "step" => some .step | "select" => some .select | _ => none

def roleOf : String → Option BoundaryRole
  | "model" => some .model | "specification" => some .specification | _ => none

def aggregationOf : String → Option AggregationKind
  | "extensive" => some .extensive | "quasiExtensive" => some .quasiExtensive
  | "conditionallyExtensive" => some .conditionallyExtensive | "intensive" => some .intensive
  | "wholeProper" => some .wholeProper | "countKeyed" => some .countKeyed
  | "extensiveAbout" => some .extensiveAbout | "interfaceLicensed" => some .interfaceLicensed
  | _ => none

def relationOf : String → Option RelationKind
  | "inverts" => some .inverts | "refines" => some .refines | "equals" => some .equals
  | "boundedBy" => some .boundedBy | _ => none

def transferOf : String → Option TransferKind
  | "exact" => some .exact | "nonneg" => some .nonneg | "restated" => some .restated | _ => none

def requirementOf : String → Option RequirementKind
  | "provable" => some .provable | "empirical" => some .empirical | _ => none

def enumField {α : Type} (b : List (String × Val)) (k : String) (parse : String → Option α)
    (ctx : String) : ReadM α := do
  let s ← need b k ctx
  match parse s with
  | some v => pure v
  | none => throw s!"{ctx}: unknown '{k}' literal '{s}'"

/-- The optional `scope` binding, read by `ReqScope.parse`. -/
def scopeField (b : List (String × Val)) (ctx : String) : ReadM ReqScope :=
  match ReqScope.parse (strField b "scope") with
  | .ok sc => pure sc
  | .error e => throw s!"{ctx}: {e}"

/-- The keyword and connection-definition name of each kind-algebra family. -/
def edgeKindOf : String → Option EdgeKind
  | "product" => some .product | "quotient" => some .quotient | "reciprocal" => some .reciprocal
  | "power" => some .power | "realPower" => some .realPower | "transcendental" => some .transcendental
  | "reference" => some .reference | "difference" => some .difference | _ => none

/-! ## Reading elements -/

def readPrinciple (d : Doc) (e : Element) : ReadM Principle := do
  let name := e.name.getD e.id
  let b := d.bindings e
  let (source, _) := d.citations e
  return { name := ⟨name⟩, id := ⟨← need b "id" s!"#principle {name}"⟩, source }

/-- A kind as read, and whether its `scale` was written. A species that subsets a genus may
omit the scale; `inheritFromGenus` then fills in the placeholder from the genus. -/
structure ReadKind where
  kind : Kind
  scaleWritten : Bool

def readKind (d : Doc) (e : Element) : ReadM ReadKind := do
  let name := e.name.getD e.id
  let b := d.bindings e
  let (source, checked) := d.citations e
  let dimension ← (d.nested e).filterMapM fun (root, f) => do
    if root != "dimension" then return none
    let fb := d.bindings f
    let base ← need fb "base" s!"#kind {name} dimension"
    let num := (intField fb "num").getD 0
    let den := (natField fb "den").getD 1
    return some ({ base := ⟨base⟩, num, den } : DimExponent)
  let (scale, scaleWritten) ← match strField b "scale" with
    | some sc => do pure (← scaleOf sc, true)
    | none =>
      if (d.subsetsModel e).isEmpty then throw s!"#kind {name}: missing 'scale'"
      else pure (.ratio, false)
  let kind : Kind :=
    { name := ⟨name⟩, id := ⟨← need b "id" s!"#kind {name}"⟩, scale,
      principle := (strField b "principle").map PrincipleName.mk,
      specializes := (d.subsetsModel e).map KindName.mk, dimension,
      standardRef := (strField b "standardRef").map StandardRef.mk,
      catalogueItem := (strField b "catalogueItem").map CatalogueItem.mk,
      symbol := (strField b "symbol").map QuantitySymbol.mk,
      coherentUnit := (strField b "coherentUnit").map UnitSymbol.mk, source, checked }
  return { kind, scaleWritten }

def readEdge (d : Doc) (e : Element) (kind : EdgeKind) : ReadM Edge := do
  let name := e.name.getD e.id
  let b := d.bindings e
  let (source, checked) := d.citations e
  let ends := (d.ends e).map KindName.mk
  let (operands, result) := match kind with
    | .difference => (ends, none)
    | _ => (ends.dropLast, ends.getLast?)
  let form : EdgeForm := match b.lookup "table" >>= asBool with
    | some true => .table
    | _ => .witness
  return { name := ⟨name⟩, kind, operands, result, form,
           powerNum := if kind == .power then intField b "num" else none,
           powerDen := if kind == .power then some ((natField b "den").getD 1) else none,
           source, checked }

def readDedicated (d : Doc) (e : Element) : ReadM Dedicated := do
  let name := e.name.getD e.id
  let b := d.bindings e
  let (source, _) := d.citations e
  return { name := ⟨name⟩, sort := ⟨← need b "sort" s!"#dedicated {name}"⟩,
           component := ⟨← need b "component" s!"#dedicated {name}"⟩,
           kind := ⟨← need b "kind" s!"#dedicated {name}"⟩, source }

def readUnit (d : Doc) (e : Element) : ReadM MetrologicalUnit := do
  let name := e.name.getD e.id
  let b := d.bindings e
  let (source, _) := d.citations e
  return { name := ⟨name⟩, kind := ⟨← need b "kind" s!"#unit {name}"⟩, symbol := ⟨← need b "symbol" s!"#unit {name}"⟩,
           source }

/-! ## The bearer layer -/

/-- An element's name relative to the model package (`Crossing::detector`). -/
def relName (pkg : Element) (e : Element) : String :=
  let q := e.qualifiedName.getD (e.name.getD e.id)
  let pre := (pkg.qualifiedName.getD (pkg.name.getD "")) ++ "::"
  if q.startsWith pre then (q.drop pre.length).toString else q

/-- Is the element a part the model can speak of as a bearer? -/
def Element.isPart (e : Element) : Bool :=
  e.type == "PartUsage" || e.type == "ItemUsage" || e.type == "OccurrenceUsage"

/-- The usages that own an element, outermost first: the parts and ports a feature written
inside a part is reached through. -/
partial def Doc.usageAncestors (d : Doc) (e : Element) (fuel : Nat := 64) : List Element :=
  if fuel == 0 then [] else
  match e.owner >>= d.get? with
  | some o => if o.isPart || o.type == "PortUsage" then d.usageAncestors o (fuel - 1) ++ [o] else []
  | none => []

/-- The feature of a definition a feature ultimately redefines (itself, if it redefines
none). -/
partial def Doc.redefinitionRoot (d : Doc) (e : Element) (fuel : Nat := 64) : Element :=
  if fuel == 0 then e else
  match (d.kids e.id).find? (·.type == "Redefinition") >>= (·.redefinedFeature) >>= d.get? with
  | some t => d.redefinitionRoot t (fuel - 1)
  | none => e

/-- The redefinitions between a feature and the feature it redefines in the end, the
feature first if it redefines one. -/
partial def Doc.redefinitions (d : Doc) (e : Element) (fuel : Nat := 64) : List Element :=
  if fuel == 0 then [] else
  match (d.kids e.id).find? (·.type == "Redefinition") >>= (·.redefinedFeature) >>= d.get? with
  | some t => e :: d.redefinitions t (fuel - 1)
  | none => []

/-- Is the feature declared inside a definition, directly or in a usage the definition
nests? Such a feature is named by its qualified name, not by a path from a part. -/
def Doc.inDefinition (d : Doc) (e : Element) : Bool :=
  ((d.usageAncestors e ++ [e]).head? >>= (·.owner) >>= d.get?).any (·.type.endsWith "Definition")

/-- A chain of model elements as a path: the first by its relative name, the rest by their
own names. -/
def Doc.pathOf (d : Doc) (pkg : Element) (full : List Element) : String :=
  match full with
  | [] => ""
  | root :: rest =>
    -- `:>> mass = …` declares no name of its own: it has the name of what it redefines
    ".".intercalate (relName pkg root :: rest.map fun e =>
      (e.name <|> (d.redefinitionRoot e).name).getD e.id)

/-- The name of the part a chain ends at. A part the chain reaches through its own owners is
named as the model's parts are (`rack1::sensor`); one it reaches through a usage that only
inherits it is named by the path, so that `rack1.sensor` and `rack2.sensor` are two parts
and not the one `Rack::sensor` they are both declared by. -/
def Doc.partName (d : Doc) (pkg : Element) (full : List Element) : Option String :=
  full.getLast?.map fun last =>
    if (d.usageAncestors last ++ [last]).map (·.id) == full.map (·.id) then relName pkg last
    else d.pathOf pkg full

/-- The parts a usage has by inheriting them from its definition, among those the model
refers to (`wanted`): each under the path that reaches it through this usage and with the
individuality its declaration gives it, so that `rack1.sensor` and `rack2.sensor` are two
parts of the model, as `partName` names them. Only a path that leads to a wanted part is
followed, so the parts listed are as many as the model's references, however wide or deep
the structure the usage inherits, and whether or not a definition contains itself. -/
partial def Doc.inheritedParts (d : Doc) (pkg : Element) (wanted : List PartName) (full : List Element) :
    List PartDecl :=
  match full.getLast? with
  | none => []
  | some last =>
    (last.typeIds.filterMap d.get?).flatMap fun t =>
      ((d.kids t.id).filter (·.isPart)).flatMap fun k =>
        let reached := full ++ [k]
        let name := d.pathOf pkg reached
        let ahead := wanted.filter (·.name.startsWith (name ++ "."))
        (if wanted.contains ⟨name⟩ then
          [{ name := ⟨name⟩, individual := if k.isIndividual then .individual else .usage }] else [])
          ++ (if ahead.isEmpty then [] else d.inheritedParts pkg ahead reached)

/-- A feature reached by a chain of model elements, as a `QuantityRef`. The chain is
completed with the usages that own its first element. -/
def Doc.quantityRef (d : Doc) (pkg : Element) (chain : List Element) : Option QuantityRef :=
  match chain with
  | [] => none
  | first :: _ =>
    let full := d.usageAncestors first ++ chain
    match full with
    | [] => none
    | root :: _ =>
      let path := d.pathOf pkg full
      let individual := (List.range full.length).reverse.findSome? fun i =>
        match full[i]? with
        | some e => if e.isPart && e.isIndividual then d.partName pkg (full.take (i + 1)) else none
        | none => none
      let part := individual <|> (if root.isPart then some (relName pkg root) else none)
      let last := full.getLast?.getD root
      -- a redefinition a definition declares: a port may type it and not the feature it redefines
      let declared := (d.redefinitions last).filter d.inDefinition
      some { path := ⟨path⟩, part := part.map PartName.mk,
             feature := some ⟨relName pkg (d.redefinitionRoot last)⟩,
             redefinitions := declared.map fun e => ⟨relName pkg e⟩,
             crossing :=
               if full.any (·.type == "PortUsage") || (!last.isPart && last.direction.isSome)
               then .crosses else .stays }

/-- The model elements a referenced feature stands for: its chain, or itself. -/
def Doc.chainOf (d : Doc) (e : Element) : List Element :=
  if e.chainingFeatures.isEmpty then [e] else e.chainingFeatures.filterMap d.get?

/-- The chain of model elements an expression reaches, if it is a feature reference or a
feature chain. -/
partial def Doc.exprChain? (d : Doc) (e : Element) : Option (List Element) :=
  match e.type with
  | "FeatureReferenceExpression" => e.referent >>= d.get? >>= fun r => some (d.chainOf r)
  | "FeatureChainExpression" => do
    let head ← e.arguments.head? >>= d.get? >>= d.exprChain?
    let target ← e.targetFeature >>= d.get?
    some (head ++ d.chainOf target)
  | _ => none

/-- An expression as a formula sees it: its text, whether it is nothing but additions, and
the features it references. `none` when the expression is of no shape the reader knows. -/
partial def Doc.exprParts (d : Doc) (pkg : Element) (e : Element) :
    Option (String × ExpressionShape × List QuantityRef) :=
  match d.exprChain? e with
  | some chain => (d.quantityRef pkg chain).map fun r => (r.path.path, .sum, [r])
  | none =>
    match e.type with
    | "InvocationExpression" => do
      let args ← e.arguments.mapM fun a => d.get? a >>= d.exprParts pkg
      let f := (e.function >>= d.get?).map (relName pkg) |>.getD "?"
      some (s!"{f}({", ".intercalate (args.map (·.1))})", .other, args.flatMap (·.2.2))
    | "OperatorExpression" => do
      let args ← e.arguments.mapM fun a => d.get? a >>= d.exprParts pkg
      let op := e.operator.getD "?"
      let text := match args.map (·.1) with
        | [a] => s!"{op}{a}"
        | ts => s!" {op} ".intercalate ts
      some (text, if op == "+" && args.all (·.2.1 == .sum) then .sum else .other, args.flatMap (·.2.2))
    | "LiteralInteger" | "LiteralRational" | "LiteralString" | "LiteralBoolean" =>
      some ((e.literalInt.map toString <|> e.literalStr <|> e.literalBool.map toString).getD "…", .sum, [])
    | _ => none

/-- The formula a feature's value states, if the value computes from other features. -/
def Doc.formula? (d : Doc) (pkg : Element) (e : Element) : Option Formula := do
  let v ← (e.value <|> ((d.kids e.id).find? (·.type == "FeatureValue") >>= (·.value))) >>= d.get?
  if v.type != "InvocationExpression" && v.type != "OperatorExpression" then none
  let (text, shape, operands) ← d.exprParts pkg v
  if operands.isEmpty then none
  some { name := ⟨relName pkg e⟩, text := ⟨text⟩, shape,
         function := if v.type == "InvocationExpression"
           then (v.function >>= d.get?).map fun f => ⟨relName pkg f⟩ else none,
         operands }

/-- The features a port definition directs across the port, those it inherits from the
definitions it specializes included; a conjugated definition has those of the definition it
conjugates. -/
def Doc.portFeatures (d : Doc) (port : Element) : List Element :=
  match port.typeIds.head? >>= d.get? with
  | none => []
  | some t =>
    let defn := if t.type == "ConjugatedPortDefinition" then (t.owner >>= d.get?).getD t else t
    let own := (d.kids defn.id).filter fun f => f.direction.isSome
    own ++ (defn.directedFeatures.filterMap d.get?).filter fun f => !own.any (·.id == f.id)

/-- What a connector end reaches: the chain of the feature it references, and the payload
feature a flow end adds to it. -/
def Doc.endChain (d : Doc) (en : Element) : List Element :=
  let target := (d.kids en.id).findSome? fun r =>
    if r.type == "ReferenceSubsetting" then r.referencedFeature >>= d.get? else none
  let payload := (d.kids en.id).findSome? fun f =>
    if f.type != "ReferenceUsage" then none else
    (d.kids f.id).find? (·.type == "Redefinition") >>= (·.redefinedFeature) >>= d.get?
  (target.map d.chainOf).getD [] ++ payload.toList

def linkKindOf : String → Option LinkKind
  | "FlowUsage" | "FlowConnectionUsage" | "SuccessionFlowUsage" | "SuccessionFlowConnectionUsage" => some .flow
  | "BindingConnectorAsUsage" => some .binding
  | "InterfaceUsage" | "ConnectionUsage" => some .connection
  | _ => none

/-- The links a connector states: its two ends as features; between two ports, one link
for each feature the port definition directs across (none, for a port that directs nothing
across). `none` when the connector does not have two ends the reader can follow. -/
def Doc.linksOf (d : Doc) (pkg : Element) (e : Element) (kind : LinkKind) : Option (List Link) :=
  match e.connectorEnds.filterMap d.get? |>.map d.endChain with
  | [a, b] => do
    let pa ← a.getLast?
    let pb ← b.getLast?
    let pairs : List (List Element × List Element) :=
      if pa.type == "PortUsage" && pb.type == "PortUsage" then
        (d.portFeatures pa).map fun f => (a ++ [f], b ++ [f])
      else [(a, b)]
    pairs.mapM fun (x, y) => do
      let source ← d.quantityRef pkg x
      let target ← d.quantityRef pkg y
      some { kind, source, target }
  | _ => none

/-- What a `ref` feature of a DSL record references, by the name of the DSL feature it
redefines or subsets: a model element's relative name, or a feature path. -/
def Doc.refsOf (d : Doc) (pkg : Element) (e : Element) (field : String) : List String :=
  (d.kids e.id).filterMap fun f =>
    let root := d.rootName? f <|>
      ((d.kids f.id).find? (·.type == "Subsetting") >>= (·.subsettedFeature) >>= d.get? >>= fun t =>
        if t.isLibrary then t.name else none)
    if root != some field then none else
    (d.kids f.id).findSome? fun r =>
      if r.type != "ReferenceSubsetting" then none else
      r.referencedFeature >>= d.get? >>= fun t =>
        -- a part is named as the model's parts are; a feature written inside a usage (a
        -- redefinition, say) or reached by a chain is named by its path, as an operand is
        let chain := d.chainOf t
        match chain with
        | [] => none
        | first :: _ =>
          let full := d.usageAncestors first ++ chain
          let last := full.getLast?.getD first
          -- a feature a definition declares is named as an operand's `feature` is; only a
          -- path that starts at a usage of the model reaches one feature of one part
          let declared := d.inDefinition first
          if last.isPart then d.partName pkg full
          else if t.chainingFeatures.isEmpty && (full.length == 1 || declared) then some (relName pkg t)
          else (d.quantityRef pkg chain).map (·.path.path)

def readComposite (d : Doc) (pkg : Element) (e : Element) : ReadM CompositeDecl := do
  let name := relName pkg e
  let ctx := s!"#composite {name}"
  let some whole := (d.refsOf pkg e "whole").head? | throw s!"{ctx}: missing 'whole'"
  let parts := d.refsOf pkg e "parts"
  if parts.isEmpty then throw s!"{ctx}: missing 'parts'"
  return { name := ⟨name⟩, sort := ⟨← need (d.bindings e) "sort" ctx⟩, whole := ⟨whole⟩,
           parts := parts.map PartName.mk }

def readOccurrence (d : Doc) (f : Element) (ctx : String) : ReadM Occurrence := do
  let b := d.bindings f
  let operands ← (d.nested f).filterMapM fun (root, op) => do
    if root != "operands" then return none
    let ob := d.bindings op
    return some ({ node := ⟨← need ob "node" s!"{ctx} operand"⟩, kind := ⟨← need ob "kind" s!"{ctx} operand"⟩ } : Operand)
  return { family := ← enumField b "family" familyOf ctx, operands,
           result := ⟨← need b "result" ctx⟩, resultKind := ⟨← need b "resultKind" ctx⟩,
           site := ⟨← need b "site" ctx⟩, op := (strField b "op").map DeclName.mk,
           member := (strField b "member").map DeclName.mk,
           inst := natField b "instance", arity := natField b "arity",
           powerNum := intField b "powerNum", powerDen := natField b "powerDen" }

def readModule (d : Doc) (pkg : Element) (e : Element) : ReadM MetrologyModule := do
  let name := e.name.getD e.id
  let ctx := s!"#module {name}"
  let b := d.bindings e
  let (source, checked) := d.citations e
  let ports ← (d.kids e.id).filterMapM fun p => do
    if p.type != "PortUsage" then return none
    let pb := d.bindings p
    return some ({ name := ⟨p.name.getD p.id⟩, node := ⟨← need pb "node" s!"{ctx} port"⟩,
                   kind := ⟨← need pb "kind" s!"{ctx} port"⟩,
                   dir := ← enumField pb "dir" portDirOf s!"{ctx} port",
                   value := (d.refsOf pkg p "value").head?.map FeatureRef.mk,
                   bearer := (d.refsOf pkg p "bearer").head?.map PartName.mk } : Port)
  let mut aggregations : List Aggregation := []
  let mut intros : List Intro := []
  let mut occurrences : List Occurrence := []
  for (root, f) in d.nested e do
    let fb := d.bindings f
    match root with
    | "aggregations" =>
      let node ← need fb "node" s!"{ctx} aggregation"
      let cls ← enumField fb "class" aggregationOf s!"{ctx} aggregation"
      aggregations := aggregations ++ [{ node := ⟨node⟩, cls, witness := (strField fb "witness").map DeclName.mk }]
    | "intros" =>
      let node ← need fb "node" s!"{ctx} intro"
      let kind ← need fb "kind" s!"{ctx} intro"
      let tier ← enumField fb "tier" tierOf s!"{ctx} intro"
      intros := intros ++ [{ node := ⟨node⟩, kind := ⟨kind⟩, tier, reason := (strField fb "reason").map IntroReason.mk }]
    | "occurrences" => occurrences := occurrences ++ [← readOccurrence d f s!"{ctx} occurrence"]
    | other => warn s!"{ctx}: unplaced nested '{other}'"
  let pair (s : String) : NodeName × DeclName :=
    match s.splitOn " := " with
    | [a, b] => (⟨a⟩, ⟨b⟩)
    | _ => (⟨s⟩, ⟨""⟩)
  let stated := (b.lookup "hypergraph" >>= asBool).getD false || !intros.isEmpty || !occurrences.isEmpty
  return { name := ⟨name⟩, title := ⟨(strField b "name").getD name⟩,
           members := (strsField b "members").map DeclName.mk, ports,
           exits := (strsField b "exits").map NodeName.mk,
           deciders := (strsField b "deciders").map fun s => let (n, d) := pair s; ⟨n, d⟩,
           aggregations,
           suppliers := (strsField b "suppliers").map fun s => let (n, d) := pair s; ⟨n, d⟩,
           role := ((strField b "role") >>= roleOf).getD .model,
           hypergraph := if stated then .stated else .unstated,
           intros, occurrences, source, checked }

def readRelation (d : Doc) (e : Element) : ReadM Relation := do
  let name := e.name.getD e.id
  let ctx := s!"#relation {name}"
  let b := d.bindings e
  let (source, _) := d.citations e
  let [left, right] := d.ends e | throw s!"{ctx}: expected two ends"
  let licenses ← (d.nested e).filterMapM fun (root, f) => do
    if root != "licenses" then return none
    let lb := d.bindings f
    return some ({ rung := ⟨← need lb "rung" s!"{ctx} license"⟩,
                   transfer := ← enumField lb "transfer" transferOf s!"{ctx} license",
                   witness := ⟨← need lb "witness" s!"{ctx} license"⟩ } : License)
  let decl (field : String) : Option DeclName := (strField b field).map DeclName.mk
  return { name := ⟨name⟩, left := ⟨left⟩, right := ⟨right⟩, kind := ← enumField b "kind" relationOf ctx,
           witness := ⟨← need b "witness" ctx⟩,
           claim := (strField b "claim").map ClaimText.mk, tolerance := decl "tolerance",
           hypotheses := (strsField b "hypotheses").map DeclName.mk, licenses, wellPosed := decl "wellPosed",
           domain := decl "domain", ambiguity := decl "ambiguity", source }

def readRequirement (d : Doc) (e : Element) : ReadM Requirement := do
  let name := e.name.getD e.id
  let ctx := s!"#req {name}"
  let b := d.bindings e
  let (source, _) := d.citations e
  let decl (field : String) : Option DeclName := (strField b field).map DeclName.mk
  return { name := ⟨name⟩, title := ⟨(strField b "name").getD name⟩, statement := ⟨← need b "statement" ctx⟩,
           kind := ← enumField b "kind" requirementOf ctx, governs := ⟨← need b "governs" ctx⟩,
           port := (strField b "port").map NodeName.mk, scope := ← scopeField b ctx, witness := decl "witness",
           spotChecks := (strsField b "spotChecks").map DeclName.mk, absent := decl "absent",
           referents := (strsField b "referents").map DeclName.mk, source }

def readTape (d : Doc) (e : Element) : ReadM Tape := do
  let name := e.name.getD e.id
  let (source, checked) := d.citations e
  let vertices := (d.nested e).filterMap fun (root, f) =>
    if root != "vertices" then none else
    let vb := d.bindings f
    some ({ name := (strField vb "name").map VertexName.mk, parents := (vb.lookup "parents").map asNats |>.getD [] } : TapeVertex)
  return { name := ⟨name⟩, vertices, source, checked }

def readMatch (d : Doc) (e : Element) : ReadM TapeMatch := do
  let name := e.name.getD e.id
  let ctx := s!"#match {name}"
  let (source, checked) := d.citations e
  let [moduleName, tape] := d.ends e | throw s!"{ctx}: expected two ends"
  let mut components : List NodeComponents := []
  let mut realized : List Realized := []
  let mut carrier : Option Carrier := none
  for (root, f) in d.nested e do
    let fb := d.bindings f
    match root with
    | "components" =>
      let node ← need fb "node" s!"{ctx} component"
      components := components ++ [{ node := ⟨node⟩, vertices := ((fb.lookup "vertices").map asNats).getD [] }]
    | "realized" =>
      realized := realized ++ [{ occ := (natField fb "occ").getD 0,
                                 interior := ((fb.lookup "interior").map asNats).getD [] }]
    | "carrier" =>
      let rung ← need fb "rung" s!"{ctx} carrier"
      carrier := some { rung := ⟨rung⟩, platform := (strField fb "platform").map PlatformName.mk }
    | other => warn s!"{ctx}: unplaced nested '{other}'"
  return { name := ⟨name⟩, moduleName := ⟨moduleName⟩, tape := ⟨tape⟩, components, realized, carrier, source, checked }

/-- A species written without a dimension vector or a scale inherits its genus's — the
subsetting carries both, and the emitter omits a vector the genus already states.
`unscaled` names the kinds whose scale was not written. -/
def inheritFromGenus (m : PkcModel) (unscaled : List KindName) : Except String PkcModel := do
  let step (ks : List Kind) (open_ : List KindName) : List Kind × List KindName :=
    ks.foldl (init := ([], open_)) fun (acc, open_) k =>
      let genus := k.specializes.findSome? fun g => ks.find? (·.name == g)
      -- the vector comes from the first genus that states one (the emitter omits a species'
      -- vector exactly when that genus's is the same)
      let dimGenus := k.specializes.findSome? fun g =>
        ks.find? fun x => x.name == g && !x.dimension.isEmpty
      let k := if !k.dimension.isEmpty then k else
        match dimGenus with
        | some g => { k with dimension := g.dimension }
        | none => k
      let (k, open_) := if !open_.contains k.name then (k, open_) else
        match genus with
        | some g => if open_.contains g.name then (k, open_)
                    else ({ k with scale := g.scale }, open_.erase k.name)
        | none => (k, open_)
      (acc ++ [k], open_)
  let mut ks := m.kinds
  let mut open_ := unscaled
  for _ in [:m.kinds.length + 1] do
    let (ks', open') := step ks open_
    if ks' == ks && open' == open_ then break
    ks := ks'; open_ := open'
  match open_ with
  | [] => return { m with kinds := ks }
  | n :: _ => throw s!"#kind {n}: missing 'scale', and no genus states one"

/-- Does the reader take the element's content by reference from the usages it reads —
a definition, whose features a port's `value`, a formula or a link names — so that it has
nothing to place of its own? -/
def Element.isReferenceOnly (e : Element) : Bool :=
  e.type.endsWith "Definition"

/-- Read a namespace of the model — the package, a nested package, or a part — into the
model: every keyworded usage, and the bearer layer of the unkeyworded ones. -/
partial def readNamespace (d : Doc) (pkg : Element) (owner : Element) (m : PkcModel)
    (unscaled : List KindName) : ReadM (PkcModel × List KindName) := do
  let mut m := m
  let mut unscaled := unscaled
  for e in d.kids owner.id do
    match d.keyword? e with
    | some "principle" => m := { m with principles := m.principles ++ [← readPrinciple d e] }
    | some "kind" =>
      let r ← readKind d e
      m := { m with kinds := m.kinds ++ [r.kind] }
      unless r.scaleWritten do unscaled := unscaled ++ [r.kind.name]
    | some "dedicated" => m := { m with dedicated := m.dedicated ++ [← readDedicated d e] }
    | some "unit" => m := { m with units := m.units ++ [← readUnit d e] }
    | some "module" => m := { m with modules := m.modules ++ [← readModule d pkg e] }
    | some "relation" => m := { m with relations := m.relations ++ [← readRelation d e] }
    | some "req" => m := { m with requirements := m.requirements ++ [← readRequirement d e] }
    | some "tape" => m := { m with tapes := m.tapes ++ [← readTape d e] }
    | some "match" => m := { m with tapeMatches := m.tapeMatches ++ [← readMatch d e] }
    | some "composite" => m := { m with composites := m.composites ++ [← readComposite d pkg e] }
    | some kw =>
      match edgeKindOf kw with
      | some k => m := { m with edges := m.edges ++ [← readEdge d e k] }
      | none => warn s!"unknown keyword '#{kw}' on {e.name.getD e.id}"
    | none =>
      if e.isStructural || e.isReferenceOnly then continue
      if e.type == "Package" then
        (m, unscaled) ← readNamespace d pkg e m unscaled
      else if e.isPart then
        m := { m with parts := m.parts ++ [{ name := ⟨relName pkg e⟩, individual := if e.isIndividual then .individual else .usage }] }
        (m, unscaled) ← readNamespace d pkg e m unscaled
      else if let some kind := linkKindOf e.type then
        match d.linksOf pkg e kind with
        | none => warn s!"{e.type} {relName pkg e}: its ends are not two features; no bearer travels by it"
        | some ls => m := { m with links := m.links ++ ls }
      else if let some f := d.formula? pkg e then
        m := { m with formulas := m.formulas ++ [f] }
      else if owner.id == pkg.id && !e.type.endsWith "Usage" then
        warn s!"unkeyworded element {e.name.getD e.id} ({e.type}) ignored"
  return (m, unscaled)

/-- Read the model package: the one top-level package outside the DSL library (or the one
named), every keyworded usage it owns, and its bearer layer. -/
def readModel (d : Doc) (packageName : Option PackageName := none) : ReadM PkcModel := do
  let pkgs := d.elements.toList.filter fun e => e.type == "Package" && !e.isLibrary && e.name != some "PKC"
    && ((e.owner >>= d.get?).map (·.type != "Package")).getD true && (packageName.isNone || e.name == packageName.map (·.name))
  let some pkg := pkgs.head? | throw "no model package found in the element list"
  let (m, unscaled) ← readNamespace d pkg pkg { packageName := ⟨pkg.name.getD pkg.id⟩ } []
  -- the parts the model refers to and does not declare: those a usage inherits
  let refs := m.formulas.flatMap (·.operands) ++ m.links.flatMap fun l => [l.source, l.target]
  let named := refs.filterMap (·.part) ++ m.modules.flatMap (·.ports.filterMap (·.bearer))
    ++ m.composites.flatMap fun c => c.whole :: c.parts
  let wanted := named.eraseDups.filter fun n => !m.parts.any (·.name == n)
  let inherited := if wanted.isEmpty then [] else
    -- the model's own parts: another package's part of the same relative name is not one
    let own := (pkg.qualifiedName.getD (pkg.name.getD "")) ++ "::"
    (d.elements.toList.filter fun e => e.isPart && (e.qualifiedName.getD "").startsWith own
      && m.parts.any (·.name.name == relName pkg e)).flatMap fun e =>
      d.inheritedParts pkg wanted (d.usageAncestors e ++ [e])
  let m := { m with parts := m.parts ++ inherited.eraseDups }
  match inheritFromGenus m unscaled with
  | .ok m' => return m'
  | .error e => throw e

/-- Read a `PkcModel` from the API element list's JSON text; the warnings are the elements
the reader could not place. -/
def read (text : String) (packageName : Option PackageName := none) :
    Except String (PkcModel × Array String) := do
  let j ← Json.parse text
  let d ← Doc.ofJson j
  let (r, warnings) := (readModel d packageName).run.run #[]
  match r with
  | .ok m => return (m, warnings)
  | .error e => throw e

end PropertyKindCalculus.Interchange.ApiJson

end Blanket
