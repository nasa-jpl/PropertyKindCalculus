/-
# Reviewable items of an environment

`items` lists what there is to review among the declarations of a scope: contract slots, kinds,
direct specializations and algebra edges. What cannot be read is reported, not dropped.
-/

module

public import PropertyKindCalculus.Review.Item
public import PropertyKindCalculus.Interchange.Harvest

set_option compiler.relaxedMetaCheck true

public section Interface

namespace PropertyKindCalculus.Review.Harvest

open Lean Meta
open PropertyKindCalculus PropertyKindCalculus.Interchange

/-- Where the harvested items are kept and how they are named. -/
structure Config where
  /-- The prefix of the artifact IRIs, ending in `/` or `#`. -/
  base : Prov.DM.Id
  repository : Prov.Review.Repository
  /-- The source file of a module, from the root of the repository; `none` when it is not there. -/
  pathOf : Name → IO (Option String)

/-- The source file of a module in the first of the source directories `dirs` that holds it:
the `srcDir`s of a package, from its root, where the harvest is run. -/
def sourceUnder (dirs : List String) (module : Name) : IO (Option String) := do
  let rel := "/".intercalate (module.components.map toString) ++ ".lean"
  for dir in dirs do
    let path := if dir == "." || dir == "" then rel else s!"{dir}/{rel}"
    if ← System.FilePath.pathExists path then return some path
  return none

/-- The origin of the declaration `c`: its module's file and its name. -/
def originOf (cfg : Config) (c : Name) : MetaM (Option Origin) := do
  let env ← getEnv
  let module := match env.getModuleIdxFor? c with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => env.mainModule
  let some path ← cfg.pathOf module | return none
  return some { base := cfg.base, repository := cfg.repository, path := ⟨path⟩,
                declaration := some ⟨toString c⟩ }

/-- What a kind states beside `KindOfProperty`, as fields. -/
def extraFields (k : Harvest.KindData) (standardTitle : Option String := none) : List Field :=
  k.dimension.map (fun d => ⟨"dimension", s!"{d.base}^{d.num}/{d.den}"⟩)
    ++ optional "standardRef" (k.standardRef.map (·.ref)) ++ optional "standardTitle" standardTitle
    ++ optional "catalogueItem" (k.catalogueItem.map (·.item))
    ++ optional "symbol" (k.symbol.map (·.symbol)) ++ optional "coherentUnit" (k.coherentUnit.map (·.symbol))

def scaleText : Scale → String
  | .nominal => "nominal" | .ordinal => "ordinal" | .interval => "interval" | .ratio => "ratio"

def familyText : EdgeKind → String
  | .product => "product" | .quotient => "quotient" | .reciprocal => "reciprocal" | .power => "power"
  | .realPower => "realPower" | .transcendental => "transcendental" | .reference => "reference"
  | .difference => "difference"

unsafe def evalContractUnsafe (c : Name) : MetaM IngestContract :=
  Meta.evalExpr IngestContract (mkConst ``IngestContract) (mkConst c)

/-- The value of an `IngestContract` constant. Replaced at run time by the evaluator. -/
@[implemented_by evalContractUnsafe]
def evalContract (_c : Name) : MetaM IngestContract :=
  throwError "values cannot be read in this environment"

/-- The reviewable items of the declarations in `scope`, sorted by artifact, and the warnings:
what was skipped, and items that share an artifact while differing in content. -/
def items (cfg : Config) (scope : Array Name) : MetaM (List Item × Array String) := do
  let env ← getEnv
  let consts := Harvest.scopedConstants env scope
  let act : Harvest.HarvestM Unit := do
    Harvest.harvestKinds consts
    Harvest.harvestAlgebra consts
  let (_, s) ← act.run { model := { packageName := ⟨"Review"⟩ } }
  let m := s.model
  let mut warnings := s.warnings
  let mut found : Array Item := #[]
  let idOf (name : KindName) : String := ((m.kind? name).map (·.id.id)).getD name.name
  let located (c : Name) : MetaM (Option Origin) := originOf cfg c
  -- each kind constant is read on its own: the model above merges the kinds that share an `id`
  let views := [(``KindOfProperty, ``Harvest.KindData.ofKind),
    (``DimensionedKind, ``Harvest.KindData.ofDimensioned),
    (``Iso80000.CataloguedKind, ``Harvest.KindData.ofCatalogued)]
  for c in consts do
    for (ty, view) in views do
      unless Harvest.hasTypeHead env c ty do continue
      let (data?, _) ← (Harvest.evalKindData view c).run s
      let some data := data? | continue
      -- the citation leaves the standard's title out, so it is read as a field of its own
      let title? ← if view != ``Harvest.KindData.ofCatalogued then pure none else
        Prod.fst <$> (Harvest.evalString c (mkApp (mkConst ``Iso80000.StandardRef.title)
          (mkApp (mkConst ``Iso80000.CataloguedKind.ref) (mkConst c)))).run s
      match ← located c with
      | some o => found := found.push (Item.ofKindFields o data.id.id (scaleText data.scale) (data.principle.map (·.id))
          (extraFields data title?))
      | none => warnings := warnings.push s!"{c}: kind skipped: its source file is not in the repository"
  for e in m.edges do
    let c := ((e.source.map (·.name)).getD e.name.name).toName
    match ← located c with
    | some o =>
      let exponent := match e.powerNum, e.powerDen with
        | some n, some d => some (n, d)
        | _, _ => none
      found := found.push (Item.ofEdge o (toString c) (familyText e.kind) (e.operands.map idOf)
        (e.result.map idOf) (e.form == .table) exponent)
    | none => warnings := warnings.push s!"{c}: edge skipped: its source file is not in the repository"
  -- each constructor `E a b` of an edge relation is one direct specialization
  for rel in consts.filter (Harvest.isEdgeRelation env ·) do
    let some (.inductInfo info) := env.find? rel | continue
    for ctor in info.ctors do
      let some ci := env.find? ctor | continue
      let concl := ci.type.getForallBody
      unless concl.isAppOfArity rel 2 do continue
      let args := concl.getAppArgs
      -- a constructor over variable kinds states a law, not an edge between two kinds
      if args.any (·.hasLooseBVars) then continue
      let read (e : Expr) : MetaM (Option String) := do
        let (name?, _) ← (Harvest.kindNameOfExpr? consts ctor "specialization" e).run s
        return name?.map idOf
      match ← read args[0]!, ← read args[1]!, ← located ctor with
      | some a, some b, some o =>
        found := found.push (Item.ofSpecialization o (toString ctor) (toString rel) a b)
      | _, _, _ => warnings := warnings.push s!"{ctor}: specialization skipped: a kind or its source file was not read"
  for c in consts do
    unless Harvest.hasTypeHead env c ``IngestContract do continue
    let contract ← try evalContract c catch ex =>
      warnings := warnings.push s!"{c}: contract not read: {← ex.toMessageData.toString}"
      continue
    match ← located c with
    | some o => found := found ++ (slotItems o contract).toArray
    | none => warnings := warnings.push s!"{c}: contract skipped: its source file is not in the repository"
  -- one artifact is one item: two contracts stating one slot differently are reported
  let mut out : Array Item := #[]
  let mut seen : Std.HashMap String Item := {}
  for i in found.qsort (fun a b => a.artifact.id < b.artifact.id) do
    match seen[i.artifact.id]? with
    | none =>
      seen := seen.insert i.artifact.id i
      out := out.push i
    | some first =>
      unless first.fingerprint == i.fingerprint do
        warnings := warnings.push s!"{i.artifact.id}: declared twice with different content: \
          only the first, in {first.artifact.locator.path.text}, is listed"
  return (out.toList, warnings)

end PropertyKindCalculus.Review.Harvest

end Interface
