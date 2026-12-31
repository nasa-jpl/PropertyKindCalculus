module

public import Lean

/-!
# The level-literal lint: a level is not entered as a number (`TOOLS.md` §8)

The house rule (`CONTRIBUTING.md`, "Examples and tests are explicit about every number") says
that an example or a test enters numbers only as named quantities of a root kind and builds
every level with `LevelKind.ofRoot`. This linter is the mechanical part of that rule. It reports

    (⟨30⟩ : Quantity dBm.toKind Int)

because nothing relates the 30 to the reference of `dBm`. It accepts

    def watt : Quantity power Float := ⟨1⟩

because a numeral at a root kind is a measured input.

A **finding** is a term the user wrote that elaborates to an application of the structure
constructor `Quantity.mk` (the anonymous constructor `⟨30⟩`, `Quantity.mk 30` and the structure
instance `{ magnitude := 30 }` all do) whose magnitude is a numeral and whose kind unfolds to

* `LevelKind.toKind _`: a `FindingClass.level` finding, an error;
* `LevelKind.gainKind _`: a `FindingClass.gain` finding, a warning, reported only under
  `set_option linter.pkc.gainLiteral true`. A gain has no reference, so the rule allows it.

A numeral is a literal or a closed arithmetic expression of literals (`30`, `-3`, `1 / 100`,
`94.0`); a variable (`⟨g⟩`) is not one. The decision is made on the elaborated term, read from
the info trees of the command, so the kind is the one Lean inferred, not the one a reader sees.

The linter is loaded as a plugin by the libraries that hold examples and tests (`lakefile.lean`),
so it runs on every file of theirs whatever the file imports, during the build. The core
library does not load it: `LevelKind.ofRoot` is where the constructor belongs.

One command is exempted with

    set_option pkc.levelLiteral.allow "the reason" in

and a blank reason is an error.

A level finding is an error, except in the modules of `awaitingDecision`, where it is a warning:
they entered levels as numbers before the rule, and what replaces each is a human decision.

What the linter cannot check: that a name says what a quantity is, that a comment or a doc
comment states the unit of a magnitude, that a number passed to anything other than
`Quantity.mk` stands for a quantity, or that an expected value was not computed by hand.
-/

public section

namespace Tools.LevelLiterals

open Lean Elab Command Meta

/-- Report a gain kind's quantity entered as a number. Off by default: a gain has no reference. -/
register_option linter.pkc.gainLiteral : Bool := {
  defValue := false
  descr := "report a `Quantity` of a gain kind (`LevelKind.gainKind`) built from a numeral"
}

/-- The reason one command may enter a level as a number. Blank is an error. -/
register_option pkc.levelLiteral.allow : String := {
  defValue := ""
  descr := "why this command may build a `Quantity` of a level kind from a numeral"
}

/-- What kind of quantity was entered as a number. -/
inductive FindingClass where
  /-- At a level kind: a number read against a reference the term does not state. -/
  | level
  /-- At a gain kind: a difference of levels, which has no reference. -/
  | gain
  deriving DecidableEq, Repr, Inhabited

/-- The structure constructor of a quantity. Named, not imported: this module needs only `Lean`. -/
def quantityMk : Name := `PropertyKindCalculus.Quantity.mk

/-- The function that makes a level kind. -/
def levelKindFn : Name := `PropertyKindCalculus.LevelKind.toKind

/-- The function that makes a gain kind. -/
def gainKindFn : Name := `PropertyKindCalculus.LevelKind.gainKind

/-- The class of a kind expression whose head is one of the two kind functions. -/
def headClass? (kind : Expr) : Option FindingClass :=
  let head := kind.getAppFn
  if head.isConstOf levelKindFn then some .level
  else if head.isConstOf gainKindFn then some .gain
  else none

/-- The class of a kind: its head definitions are unfolded until `LevelKind.toKind` or
`LevelKind.gainKind` is at the head, or nothing unfolds. -/
def kindClass? (kind : Expr) : MetaM (Option FindingClass) := do
  let reduced ← withTransparency .default <|
    whnfHeadPred kind fun e => pure (headClass? e).isNone
  return headClass? reduced

/-- Operations with one operand that keep a numeral a numeral. -/
def unaryOps : List Name :=
  [``Neg.neg, `Inv.inv, ``Nat.cast, ``Int.cast, ``NatCast.natCast, ``IntCast.intCast, `Rat.cast,
   `RatCast.ratCast, ``Float.neg, ``Float.ofNat, ``Float.ofInt, ``Nat.toFloat, ``Int.neg]

/-- Operations with two operands that keep numerals a numeral. -/
def binaryOps : List Name :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``Add.add, ``Sub.sub,
   ``Mul.mul, ``Div.div, ``HMod.hMod, ``Mod.mod, ``Float.add, ``Float.sub, ``Float.mul, ``Float.div]

/-- A literal, or a closed arithmetic expression of literals. -/
partial def isNumeral (e : Expr) : Bool :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal _) => true
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | none => false
    | some f =>
      if f == ``OfNat.ofNat then args.size == 3 && isNumeral args[1]!
      else if f == ``OfScientific.ofScientific || f == ``Float.ofScientific then
        args.size ≥ 3 && isNumeral args[args.size - 3]! &&
          (args[args.size - 2]!.isConstOf ``true || args[args.size - 2]!.isConstOf ``false) &&
          isNumeral args.back!
      else if unaryOps.contains f then args.size ≥ 1 && isNumeral args.back!
      else if binaryOps.contains f then
        args.size ≥ 2 && isNumeral args[args.size - 2]! && isNumeral args.back!
      else false

/-- One term that enters a quantity of a level or gain kind as a number. -/
structure Finding where
  /-- Level or gain. -/
  cls : FindingClass
  /-- The term as written. -/
  stx : Syntax
  /-- The kind Lean inferred for the quantity. -/
  kind : Expr
  /-- The local context of the term, to print the kind. -/
  ctx : ContextInfo
  /-- The local variables of the term. -/
  lctx : LocalContext

/-- The finding of an elaborated term, if it is one. -/
def findingOf? (ctx : ContextInfo) (info : TermInfo) : IO (Option Finding) := do
  -- Only a term the user wrote: a macro's intermediate syntax has no source range of its own.
  unless info.stx.getHeadInfo matches .original .. do return none
  ctx.runMetaM info.lctx do
    let e ← instantiateMVars info.expr
    unless e.isAppOfArity quantityMk 3 do return none
    unless isNumeral (e.getArg! 2) do return none
    let kind := e.getArg! 0
    let some cls ← kindClass? kind | return none
    return some { cls, stx := info.stx, kind, ctx, lctx := info.lctx }

/-- Every finding of the command just elaborated, innermost terms only: `(⟨30⟩ : T)` and the
`⟨30⟩` inside it elaborate to the same term, and the report names the constructor. -/
def findings : CommandElabM (Array Finding) := do
  let mut all : Array (Lean.Syntax.Range × Finding) := #[]
  for tree in ← getInfoTrees do
    let found ← tree.foldInfoM (init := (#[] : Array Finding)) fun ctx info acc => do
      let .ofTermInfo ti := info | return acc
      match ← findingOf? ctx ti with
      | some f => return acc.push f
      | none => return acc
    for f in found do
      let some range := f.stx.getRange? | continue
      unless all.any (·.1 == range) do all := all.push (range, f)
  let inner := all.filter fun (r, _) =>
    !all.any fun (q, _) => q != r && r.start ≤ q.start && q.stop ≤ r.stop
  return (inner.qsort fun a b => a.1.start < b.1.start).map (·.2)

/-- The modules whose level findings are warnings: each entered levels as numbers before the
rule was adopted, and what replaces them is a human decision. A module leaves this list when
its findings are gone; none is added. -/
def awaitingDecision : List Name :=
  [`PropertyKindCalculus.Tests.Core.Level,
   `ForPhysLib.Electromagnetism.Annex.Levels,
   `ForPhysLib.Exhibits.Electromagnetism.Findings,
   `ForPhysLib.Scorecard]

/-- The message of a finding. -/
def Finding.message (f : Finding) : IO MessageData := do
  let kind ← f.ctx.runMetaM f.lctx (return m!"{← ppExpr f.kind}")
  match f.cls with
  | .level => return m!"a level is entered as a number: this builds a quantity of the level \
      kind `{kind}` from a numeral, and nothing relates the numeral to the reference of that \
      kind.\n\
      Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind \
      (CONTRIBUTING.md, \"Examples and tests are explicit about every number\"), or exempt this \
      command with `set_option pkc.levelLiteral.allow \"the reason\" in`."
  | .gain => return m!"a gain is entered as a number: this builds a quantity of the gain kind \
      `{kind}` from a numeral. A gain has no reference, so the rule allows it; \
      this is reported because `linter.pkc.gainLiteral` is set."

/-- The linter: an error for each level finding (a warning in a module of `awaitingDecision`),
a warning for each gain finding when asked. An exemption holds for one command: the option is
set with `set_option … in`, and a `set_option` command that sets it for the commands that
follow is an error, so a build cannot pass with one. The options alone do not tell that case
from an `in` around `#guard_msgs in`, whose guarded command is linted with the option already
set, so the error is on the `set_option` command and the findings after it are not repeated. -/
def levelLiteralLinter : Linter where
  run := fun cmd => do
    let standing := (← getOptions).contains pkc.levelLiteral.allow.name
    if standing && cmd.isOfKind ``Lean.Parser.Command.set_option
        && cmd[1].getId == pkc.levelLiteral.allow.name then
      logErrorAt cmd "`pkc.levelLiteral.allow` exempts one command: write \
        `set_option pkc.levelLiteral.allow \"the reason\" in` before that command. It may not be \
        set for the commands that follow."
    withSetOptionIn (fun stx => do
    let opts ← getOptions
    let reason := pkc.levelLiteral.allow.get opts
    let allowed := !reason.all Char.isWhitespace
    if !standing && opts.contains pkc.levelLiteral.allow.name && !allowed then
      logErrorAt stx "`pkc.levelLiteral.allow` needs a reason: an exemption without one \
        silences the level-literal lint instead of recording why the level is a number"
    let reportGains := linter.pkc.gainLiteral.get opts
    let pending := awaitingDecision.contains (← getEnv).mainModule
    for f in ← findings do
      match f.cls with
      | .level =>
        unless allowed do
          if pending then logWarningAt f.stx (← f.message) else logErrorAt f.stx (← f.message)
      | .gain => if reportGains then logWarningAt f.stx (← f.message)) cmd

initialize addLinter levelLiteralLinter

end Tools.LevelLiterals
