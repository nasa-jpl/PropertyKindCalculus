/-
# The level-literal lint, on its own cases (`TOOLS.md` §8)

The `Tests` library loads `Tools.LevelLiterals` as a plugin, so the linter runs on this file as
it does on every test. Each `#guard_msgs` below pins what it says about one way of writing a
quantity: an error at a level kind, nothing at a root kind, nothing for a variable, a warning
at a gain kind only when asked, and what an exemption needs.
-/

module

public import PropertyKindCalculus

namespace PropertyKindCalculus.Tests.LevelLiteralLint

open PropertyKindCalculus

/-- Electric power, the root kind of the level below. -/
def power : KindOfProperty := { id := "power", scale := .ratio }

/-- Power level re 1 mW. -/
def dBm : LevelKind := ⟨power, .power, "1 mW"⟩

/-! ## Accepted: a number at a root kind, and a level built from two of them -/

#guard_msgs in
def oneMilliwatt : Quantity power Float := ⟨0.001⟩

#guard_msgs in
def oneWatt : Quantity power Float := Quantity.mk 1

#guard_msgs in
def tenWatts : Quantity power Float := { magnitude := 2 * 5 }

#guard_msgs in
def oneWattLevel : Quantity dBm.toKind Float := dBm.ofRoot oneMilliwatt oneWatt

/-! ## Accepted: a constructor applied to a variable is not a numeral -/

#guard_msgs in
def relabel (g : Int) : Quantity dBm.toKind Int := ⟨g⟩

/-! ## Flagged: a level kind, in each of the three ways of writing the constructor -/

/--
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
-/
#guard_msgs in
example : Quantity dBm.toKind Int := ⟨30⟩

/--
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
-/
#guard_msgs in
example : Quantity dBm.toKind Int := Quantity.mk (-3)

/--
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
-/
#guard_msgs in
example : Quantity dBm.toKind Float := { magnitude := 1 / 100 }

/-! ## Flagged on the inferred kind: no level kind is written at the numeral -/

/-- A level kind behind a definition: the linter unfolds it. -/
def receivedPower : KindOfProperty := dBm.toKind

/--
error: a level is entered as a number: this builds a quantity of the level kind `receivedPower` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
-/
#guard_msgs in
example : Quantity receivedPower Float := ⟨94.0⟩

-- The second operand of `≤` has no type written: one finding for each numeral.

/--
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
---
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
-/
#guard_msgs in
example : (⟨80⟩ : Quantity dBm.toKind Int) ≤ ⟨85⟩ := by decide

/-! ## A remainder of literals is a numeral; a scientific numeral with a variable exponent is not -/

/--
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
-/
#guard_msgs in
example : Quantity dBm.toKind Int := ⟨7 % 4⟩

#guard_msgs in
def scaled (n : Nat) : Quantity dBm.toKind Float := ⟨OfScientific.ofScientific 5 true n⟩

/-! ## Flagged as arguments of a lemma, in the proof term of an `example`

The levels are arguments of a lemma applied in a proof term, between a bare number and two
constructors applied to a variable. Each of the four numerals is a finding, at the kind the
lemma's signature gives it; `⟨g⟩` is not one, and neither is `(30 : Int)`, which is not a
quantity. -/

/-- Power level re 1 W: the same root as `dBm`, another reference. -/
def dBW : LevelKind := ⟨power, .power, "1 W"⟩

/-- A lemma about two levels and a gain at each of two references. -/
theorem sameWidth (_d : Int)
    (_a _b : Quantity dBm.toKind Int) (_g : Quantity dBm.gainKind Int)
    (_a' _b' : Quantity dBW.toKind Int) (_g' : Quantity dBW.gainKind Int) : True := trivial

/--
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
---
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
---
error: a level is entered as a number: this builds a quantity of the level kind `dBW.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
---
error: a level is entered as a number: this builds a quantity of the level kind `dBW.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
-/
#guard_msgs in
example (g : Int) : True :=
  sameWidth (30 : Int) ⟨30⟩ ⟨50⟩ ⟨g⟩ ⟨0⟩ ⟨20⟩ ⟨g⟩

/-! ## Gain kinds: silent unless asked, then a warning -/

#guard_msgs in
def cableLoss : Quantity dBm.gainKind Int := ⟨-3⟩

/--
warning: a gain is entered as a number: this builds a quantity of the gain kind `dBm.gainKind` from a numeral. A gain has no reference, so the rule allows it; this is reported because `linter.pkc.gainLiteral` is set.
-/
#guard_msgs in
set_option linter.pkc.gainLiteral true in
example : Quantity dBm.gainKind Int := ⟨-3⟩

/-! ## The exemption: one command, with a reason -/

#guard_msgs in
set_option pkc.levelLiteral.allow "pins the magnitude `LevelKind.shift` returns" in
example : dBm.shift (relabel 30) cableLoss = ⟨27⟩ := rfl

/--
error: `pkc.levelLiteral.allow` needs a reason: an exemption without one silences the level-literal lint instead of recording why the level is a number
---
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
-/
#guard_msgs in
set_option pkc.levelLiteral.allow " " in
example : Quantity dBm.toKind Int := ⟨30⟩

/-! ## The exemption set for the commands that follow is an error and exempts none -/

section

/--
error: `pkc.levelLiteral.allow` exempts one command: write `set_option pkc.levelLiteral.allow "the reason" in` before that command. Set for the commands that follow, it exempts none of them.
-/
#guard_msgs in
set_option pkc.levelLiteral.allow "every level in this section"

/--
error: a level is entered as a number: this builds a quantity of the level kind `dBm.toKind` from a numeral, and nothing relates the numeral to the reference of that kind.
Build the level with `LevelKind.ofRoot` from a reference and a quantity of the root kind (CONTRIBUTING.md, "Examples and tests are explicit about every number"), or exempt this command with `set_option pkc.levelLiteral.allow "the reason" in`.
-/
#guard_msgs in
example : Quantity dBm.toKind Int := ⟨30⟩

end

end PropertyKindCalculus.Tests.LevelLiteralLint
