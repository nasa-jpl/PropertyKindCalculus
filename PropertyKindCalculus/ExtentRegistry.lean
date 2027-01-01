/-
# `extent_pairing` — a pairing of a point kind with its extent kind, on authority

    /-- What separates two readings is a duration. -/
    extent_pairing timestamp_extent : ExtentKind timestamp duration :=
      cite "ISO 80000-3" "3-9"

The command declares the theorem `timestamp_extent` and records the pairing with its source. It
is the only way to a witness `ExtentKind p e` that is neither a ratio-scale kind with itself nor
a level kind with its gain kind (`PropertyKindCalculus.Extent`).

**Why a command.** `@[kindAttest]` and the other attributes mark a declaration that already has
its value. Here the witness must not exist before the source is given, so the act that records
the source has to be the one that makes the proof.

**What is checked**, each a build error:

  * the document and the item are given, and the two kinds are closed terms;
  * the point kind is ordered and the extent kind is ratio-scale;
  * the point kind has no extent kind yet. A ratio-scale kind has itself and a level kind has its
    gain kind, so neither can be a point kind here; any other kind has at most one pairing. Kinds
    are compared up to definitional equality, so another name for the same kind is the same kind.
    A level kind is recognized by the `id` that `LevelKind.toKind` builds, which starts with `level[`;
  * with the dimension layer, the two dimensions are equal
    (`PropertyKindCalculus.ExtentDimension`, which adds its check to `extentPairingChecks`).

**What is not checked.** That the source says what the pairing claims. A first pairing of a point
kind with the wrong ratio-scale kind of the same dimension, under a false citation, is accepted.
It is on the record: `#extent_pairings` lists every pairing with its source, and the list is
pinned in `tests/PropertyKindCalculus/Tests/ExtentPairings.lean`, so a new pairing is a visible
change to a test.
-/

module

public import Lean
public import PropertyKindCalculus.Extent
import all PropertyKindCalculus.Extent

-- The extension serves the commands below and the audit executable, so the phase check is relaxed
-- for this file (the module system's mixed-use escape, as in `ApiSurface.lean`).
set_option compiler.relaxedMetaCheck true

public section Interface

namespace PropertyKindCalculus

open Lean Meta

/-- One registered pairing, with the source that says so. -/
structure ExtentPairing where
  /-- The theorem `ExtentKind point extent` the registration declared. -/
  decl : Name
  /-- The kind of the points: a closed term. -/
  point : Expr
  /-- The kind of what separates two of them: a closed term. -/
  extent : Expr
  /-- The document cited. Not blank. -/
  document : String
  /-- The clause or the item of the document. Not blank. -/
  item : String
  /-- The module the pairing was registered in. -/
  module : Name
  deriving Inhabited

/-- Every registered pairing, local and imported. -/
initialize extentPairingExt :
    SimplePersistentEnvExtension ExtentPairing (Array ExtentPairing) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun a e => a.push e
    addImportedFn := fun ess => ess.foldl (init := #[]) (· ++ ·)
  }

/-- Every registered pairing in the environment, in registration order. -/
def extentPairings (env : Environment) : Array ExtentPairing := extentPairingExt.getState env

/-- Further checks of a pairing `(point, extent)`, run at registration. A layer above the core adds
its check in an `initialize` block; a check refuses a pairing by throwing. -/
initialize extentPairingChecks : IO.Ref (Array (Expr → Expr → MetaM Unit)) ← IO.mkRef #[]

/-- The scale of a closed kind, by reduction. -/
private def scaleOf (kind : Expr) : MetaM Name := do
  let s ← whnf (mkApp (mkConst ``KindOfProperty.scale) kind)
  let some c := s.constName?
    | throwError "the scale of{indentExpr kind}\ndoes not reduce to one of the four scale types, \
        so the pairing cannot be checked"
  return c

/-- The literal a closed string starts with: the leftmost operand of its concatenations. -/
private partial def leadingLiteral? (e : Expr) : MetaM (Option String) := do
  let e ← whnfCore e
  if let .lit (.strVal s) := e then return some s
  if e.isAppOfArity ``HAppend.hAppend 6 then return ← leadingLiteral? (e.getArg! 4)
  if e.isAppOfArity ``String.append 2 then return ← leadingLiteral? (e.getArg! 0)
  match ← unfoldDefinition? e with
  | some e' => leadingLiteral? e'
  | none => return none

/-- Is the ordinal kind the kind of a level? It is recognized by the `id` that `LevelKind.toKind`
builds and not by the use of that function, so a level kind rebuilt field by field is one too. -/
private def isLevelKind (kind : Expr) : MetaM Bool := do
  let id := mkApp (mkConst ``KindOfProperty.id) kind
  let some s ← leadingLiteral? id
    | throwError "the `id` of the ordinal kind{indentExpr kind}\ndoes not reduce, so it cannot be \
        told whether it is the kind of a level"
  return s.startsWith "level["

/-- The registered pairing whose point kind is `point`, if there is one. -/
def findExtentPairing? (point : Expr) : MetaM (Option ExtentPairing) := do
  (extentPairings (← getEnv)).findM? fun e => withNewMCtxDepth (isDefEq e.point point)

/-- What `extent_pairing` checks before it declares anything. -/
private def checkPairing (point extent : Expr) : MetaM Unit := do
  let pointScale ← scaleOf point
  if pointScale == ``ScaleType.nominal then
    throwError "the point kind{indentExpr point}\nis nominal: nothing lies between two of its \
      properties, so nothing separates them"
  let extentScale ← scaleOf extent
  unless extentScale == ``ScaleType.ratio do
    throwError "the extent kind{indentExpr extent}\nis not ratio scale: what separates two points \
      has a true zero, \"no separation\", which no convention moves"
  if pointScale == ``ScaleType.ratio then
    throwError "the point kind{indentExpr point}\nis ratio scale, so it is its own extent kind \
      (`ExtentKind.ofRatio`) and takes no other"
  if pointScale == ``ScaleType.ordinal then if ← isLevelKind point then
    throwError "the point kind{indentExpr point}\nis a level kind, so its extent kind is its gain \
      kind (`LevelKind.gainKind_extent`) and it takes no other"
  if let some e ← findExtentPairing? point then
    throwError "the point kind{indentExpr point}\nalready has an extent kind: '{e.decl}' pairs it \
      with{indentExpr e.extent}\nciting {e.document}, {e.item}. A point kind has one extent kind"
  let checks ← extentPairingChecks.get
  if checks.isEmpty && (← getEnv).contains `PropertyKindCalculus.DimensionedKind then
    throwError "the dimension layer is imported and its check of a pairing is not: add \
      `meta import PropertyKindCalculus.ExtentDimension`"
  for check in checks do check point extent

open Elab Command Term in
/-- `extent_pairing name : ExtentKind p e := cite "document" "item"` declares the theorem
`name : ExtentKind p e` and records it with its source. The module documentation lists what is
checked and what is not. -/
elab doc?:(docComment)? "extent_pairing " n:ident " : " t:term " := " &"cite " document:str ppSpace
    item:str : command => do
  for s in [document, item] do
    if s.getString.all Char.isWhitespace then
      throwErrorAt s "`extent_pairing` needs a source, the document and the clause or item in it \
        that says what separates two points of this kind"
  let name := (← getCurrNamespace) ++ n.getId
  let (point, extent) ← runTermElabM fun _ => do
    let type ← instantiateMVars (← elabType t)
    synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    let .app (.app (.const ``ExtentKind _) point) extent := type
      | throwErrorAt t "expected a pairing `ExtentKind point extent`"
    if type.hasFVar || type.hasMVar || type.hasLevelParam then
      throwErrorAt t "the two kinds of a pairing must be closed terms: one registration is one \
        pairing with one source"
    withRef t <| checkPairing point extent
    let order := mkApp (mkConst ``ScaleType.AllowsOrder) (mkApp (mkConst ``KindOfProperty.scale) point)
    let proof := mkAppN (mkConst ``ExtentKind.mk) #[point, extent,
      ← mkExpectedTypeHint (mkConst ``True.intro) order,
      ← mkExpectedTypeHint (← mkEqRefl (mkConst ``ScaleType.ratio))
        (mkApp (mkConst ``KindOfProperty.IsRational) extent),
      mkApp2 (mkConst (.num (``ExtentKind.Authorized ++ `_grant) 0)) point extent]
    addDecl <| .thmDecl { name, levelParams := [], type, value := proof }
    addDeclarationRangesFromSyntax name (← getRef) n
    addTermInfo' n (mkConst name) (isBinder := true)
    addDocString' name mkNullNode doc?
    return (point, extent)
  modifyEnv fun env => extentPairingExt.addEntry env {
    decl := name, point, extent, document := document.getString, item := item.getString
    module := env.mainModule }

/-- The pairs of pairings that give one point kind two extent kinds. Registration refuses a second
pairing it can see; two modules that do not import each other are only seen together here. -/
def extentPairingConflicts : MetaM (Array (ExtentPairing × ExtentPairing)) := do
  let all := extentPairings (← getEnv)
  let mut out := #[]
  for i in [0:all.size] do
    for j in [i+1:all.size] do
      if ← withNewMCtxDepth (isDefEq all[i]!.point all[j]!.point) then
        out := out.push (all[i]!, all[j]!)
  return out

/-- A pairing as a line of the list. -/
def ExtentPairing.line (e : ExtentPairing) : MetaM String := do
  return s!"{e.decl}: {← ppExpr e.point} → {← ppExpr e.extent} [{e.document}, {e.item}]"

open Elab Command in
/-- `#extent_pairings` lists every registered pairing in the environment with its source, sorted.
It fails when two of them have the same point kind. -/
elab "#extent_pairings" : command => liftTermElabM do
  let conflicts ← extentPairingConflicts
  unless conflicts.isEmpty do
    let lines := conflicts.map fun (a, b) => s!"  {a.decl} ({a.module}) and {b.decl} ({b.module})"
    throwError "a point kind has one extent kind, and these pairings give one of them \
      two:\n{"\n".intercalate lines.toList}"
  let lines ← (extentPairings (← getEnv)).mapM (·.line)
  logInfo m!"{lines.size} extent pairing(s) on authority:\n\
    {"\n".intercalate (lines.qsort (· < ·)).toList}"

end PropertyKindCalculus

end Interface
