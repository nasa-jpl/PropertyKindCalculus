/-
`PropertyKindCalculus.Uncertainty.Adequacy32` — the **certified runtime adequacy carrier** over
`Float32` (Stage 3.3 closed from the runtime side).

`Adequacy` runs the swamping/cancellation checks over binary64 `Float` and *emulates* the binary32
ulp with `exp2 (floor (log2 …))`; the sum it judges is a binary64 sum, so no theorem can connect
its verdict to `round₃₂`. This carrier computes in `Float32` itself. On the pinned toolchain
`Float32` is `structure Float32 where toModel : Float32.Model` with `+`, `-`, `isFinite`, `toBits`
defined through core's IEEE binary32 model, and FloatLib's native bridge
(`ExecFloat.Binary.ofFloat32_add_of_isFinite`) carries a finite `Float32` sum to the
`ExecFloat.Binary 8 23` sum — the executable model TorchLean's `isAddAbsorbed`/`roundAt_add_eq_left_of_isAddAbsorbed`
and `ExecBridge.exec_verdict_sound` are stated over.

The swamping test is therefore `isAddAbsorbed`-shaped — *the at-risk uncertainty added to the sum leaves
the sum unchanged* — so `add_flag_sound` is a theorem, not a mapping: when the flag fires on finite
operands, the exact real sum rounds back under `round₃₂`. No `log2`/`exp2` (the `opaque` externs)
appear. What stays trusted is exactly what FloatLib names: the compiled `lean_float32_*` primitives
agree with `Float32.Model`.

**What "certified" promises, exactly.** `add_flag_sound` is the flagged-`+` direction of A3: *when the
swamping flag fires on finite operands, the uncertainty was absorbed* (`round₃₂ (v + δ) = v`). It does
not certify a *clean* report (no theorem says an unflagged `+` kept the uncertainty), and the
cancellation flag at `−` is the same decidable rule as `Adequacy.sub`, backed by the `ℝ`-level
`Sterbenz32.relUnc_amplifies` but not by a runtime theorem. The value arithmetic is genuine binary32
throughout; the certificate is about the flag.
-/

module

public import PropertyKindCalculus.Uncertainty.Carriers
public import PropertyKindCalculus.Uncertainty.Adequacy
public import PropertyKindCalculus.Uncertainty.Adequacy.ExecBridge
public import FloatLib.Floats.Formats.IEEE754.Native.AddSub
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.MulDiv
public import Batteries.Data.Float.Lemmas

@[expose] public section Blanket

namespace PropertyKindCalculus.Uncertainty

open PropertyKindCalculus.Paradigm

/-- **The certified numerical-adequacy carrier**: `Adequacy` with `Float32` magnitudes and
uncertainties. -/
structure Adequacy32 where
  /-- The computed magnitude (over `Float32`). -/
  value : Float32
  /-- The absolute uncertainty contribution carried to this value. -/
  unc : Float32
  /-- The accumulated adequacy report. -/
  report : AdequacyReport := {}
  deriving Repr

namespace Adequacy32

def input (v u : Float32) : Adequacy32 := { value := v, unc := u }
def exact (v : Float32) : Adequacy32 := { value := v, unc := 0.0 }
def isAdequate (a : Adequacy32) : Bool := a.report.absorptions == 0 && a.report.cancellations == 0
def mapVal (f : Float32 → Float32) (a : Adequacy32) : Adequacy32 := { a with value := f a.value }

/-- The at-risk uncertainty at an addition: the smaller-magnitude operand's. -/
def riskUnc (a b : Adequacy32) : Float32 := if a.value.abs ≤ b.value.abs then a.unc else b.unc

/-- **The swamping test**, `isAddAbsorbed`-shaped: a positive at-risk uncertainty that, added to the
binary32 sum, leaves it *bit-for-bit* unchanged — the same equality TorchLean's `isAddAbsorbed` decides
on the model (so `−0 + δ = δ` is never a hit, and NaN never equals itself). -/
def absorbed (v δ : Float32) : Bool := decide (0.0 < δ) && ((v + δ).toBits == v.toBits)

/-- **Addition with a swamping check** (compare `Adequacy.add`). -/
protected def add (a b : Adequacy32) : Adequacy32 :=
  let v := a.value + b.value
  let m := a.report.merge b.report
  { value := v, unc := a.unc + b.unc,
    report := if absorbed v (riskUnc a b) then { m with absorptions := m.absorptions + 1 } else m }

/-- **Subtraction with a cancellation check** (compare `Adequacy.sub`). -/
protected def sub (a b : Adequacy32) : Adequacy32 :=
  let v := a.value - b.value
  let u := a.unc + b.unc
  let flagged := decide (0.0 < u) && decide (v.abs ≤ u) && decide (v.abs < a.value.abs)
  let m := a.report.merge b.report
  { value := v, unc := u,
    report := if flagged then { m with cancellations := m.cancellations + 1 } else m }

protected def mul (a b : Adequacy32) : Adequacy32 :=
  { value := a.value * b.value,
    unc := a.value.abs * b.unc + b.value.abs * a.unc,
    report := a.report.merge b.report }

protected def div (a b : Adequacy32) : Adequacy32 :=
  { value := a.value / b.value,
    unc := (a.value.abs * b.unc + b.value.abs * a.unc) / (b.value * b.value),
    report := a.report.merge b.report }

instance : Zero Adequacy32 := ⟨exact 0.0⟩
instance : One Adequacy32 := ⟨exact 1.0⟩
instance : Add Adequacy32 := ⟨Adequacy32.add⟩
instance : Sub Adequacy32 := ⟨Adequacy32.sub⟩
instance : Mul Adequacy32 := ⟨Adequacy32.mul⟩
instance : Div Adequacy32 := ⟨Adequacy32.div⟩
instance : Min Adequacy32 :=
  ⟨fun a b => { value := min a.value b.value, unc := max a.unc b.unc,
                report := a.report.merge b.report }⟩
instance : Max Adequacy32 :=
  ⟨fun a b => { value := max a.value b.value, unc := max a.unc b.unc,
                report := a.report.merge b.report }⟩
/-- Real power, 0th-order like the transcendentals: the value is `Float32.pow`, the uncertainty the
larger operand uncertainty, the reports merged. -/
instance : Pow Adequacy32 Adequacy32 :=
  ⟨fun a b => { value := Float32.pow a.value b.value, unc := max a.unc b.unc,
                report := a.report.merge b.report }⟩
instance : Coe Nat Adequacy32 := ⟨fun n => exact n.toFloat32⟩

/-- As in `Adequacy`: the selectors carry the larger uncertainty of both operands (a perturbation may
switch the winner), and the transcendentals map the value and pass the uncertainty through — the
carrier's claim is the verdict at `+`/`−`, not a derivative-based propagation (which is singular at,
e.g., `sqrt 0`). The `opaque` externs `Float32.exp`/`log`/… are the carrier's *values*, not part of
any verdict. -/
instance : MathCarrier Adequacy32 where
  exp a := mapVal Float32.exp a
  log a := mapVal Float32.log a
  sin a := mapVal Float32.sin a
  cos a := mapVal Float32.cos a
  sinh a := mapVal Float32.sinh a
  cosh a := mapVal Float32.cosh a
  tanh a := mapVal Float32.tanh a
  sqrt a := mapVal Float32.sqrt a
  abs a := mapVal Float32.abs a
  pi := exact 3.1415927

instance : NumCarrier Adequacy32 := {}

/-! ## Soundness of the flag

The chain, each step a theorem: core's `Float32` *is* `Float32.Model` (`Float32.toBits_inj`,
Batteries) → FloatLib's native bridge takes a finite `Float32` sum to the `ExecFloat.Binary 8 23`
sum (`ofFloat32_add_of_isFinite`) → TorchLean's `roundAt_add_eq_left_of_isAddAbsorbed`, re-exposed as
`ExecBridge.exec_verdict_sound`, reads the absorbed sum as `round₃₂` of the exact real sum. -/

open FloatLib.Floats (ExecFloat)
open FloatLib.Floats.ExecFloat.Binary (toModel isFinite ofFloat32_add_of_isFinite
  toModel_ofFloat32)
open FloatLib.Floats.Formats.BinaryInterchange (Model FloatFormat)
open TorchLean.IEEE754 (isAddAbsorbed)
open PropertyKindCalculus.Fp32 (round32)

/-- A `Float32` read into the binary32 executable model. -/
abbrev ofFloat32 (v : Float32) : ExecFloat.Binary 8 23 := ExecFloat.Binary.ofFloat32 v

/-- Finiteness is the same question on `Float32` and on its image in the binary32 model. -/
theorem isFinite_ofFloat32 (v : Float32) : isFinite (ofFloat32 v) = v.isFinite := by
  have h := Model.isFinite_toModel (fmt := FloatFormat.binary32) (by decide)
    (Model.ofFloat32Model v.toModel)
  rw [Model.toModel_ofFloat32Model] at h
  exact h.symm

/-- FloatLib's native bridge, read as the model sum of the images (`+` on the model is
`ExecFloat.add` definitionally). -/
theorem add_ofFloat32 {v δ : Float32} (hv : v.isFinite = true) (hδ : δ.isFinite = true) :
    ExecFloat.add (ofFloat32 v) (ofFloat32 δ) = ofFloat32 (v + δ) :=
  (ofFloat32_add_of_isFinite v δ hv hδ).symm

/-- The bit equality the runtime test decides is `Float32` equality (`Float32.toBits_inj`). -/
theorem add_eq_of_absorbed {v δ : Float32} (h : absorbed v δ = true) : v + δ = v :=
  Float32.toBits_inj.mp (eq_of_beq ((Bool.and_eq_true _ _).mp h).2)

/-- The at-risk uncertainty is positive when the flag fires. -/
theorem pos_of_absorbed {v δ : Float32} (h : absorbed v δ = true) : 0.0 < δ :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1

/-- **The runtime flag is TorchLean's model verdict**: on finite operands, `absorbed v δ` is
`isAddAbsorbed (ofFloat32 v) (ofFloat32 δ)`. -/
theorem absorbs_of_absorbed {v δ : Float32} (hv : v.isFinite = true) (hδ : δ.isFinite = true)
    (h : absorbed v δ = true) : isAddAbsorbed (ofFloat32 v) (ofFloat32 δ) = true := by
  have h2 : ExecFloat.add (ofFloat32 v) (ofFloat32 δ) = ofFloat32 v := by
    rw [add_ofFloat32 hv hδ, add_eq_of_absorbed h]
  exact decide_eq_true h2

/-- An absorbed sum of finite operands is finite on the model (it *is* `ofFloat32 v`). -/
theorem isFinite_add_of_absorbed {v δ : Float32} (hv : v.isFinite = true) (hδ : δ.isFinite = true)
    (h : absorbed v δ = true) : isFinite (ExecFloat.add (ofFloat32 v) (ofFloat32 δ)) = true := by
  rw [add_ofFloat32 hv hδ, add_eq_of_absorbed h, isFinite_ofFloat32]; exact hv

/-- **A3 at the runtime carrier — Stage 3.3 closed from the runtime side.** When `absorbed v δ`
fires on finite `Float32` operands, the exact real sum of the values they denote rounds back to
`v` under `round₃₂`: the computed verdict is the specified one. -/
theorem add_flag_sound {v δ : Float32} (hv : v.isFinite = true) (hδ : δ.isFinite = true)
    (h : absorbed v δ = true) :
    round32 ((toModel (ofFloat32 v)).toReal + (toModel (ofFloat32 δ)).toReal) =
      (toModel (ofFloat32 v)).toReal :=
  Adequacy.exec_verdict_sound (isFinite_add_of_absorbed hv hδ h) (absorbs_of_absorbed hv hδ h)

/-- The carrier's `+` raises the absorption count exactly when `absorbed` fires on the sum and the
at-risk uncertainty — so `add_flag_sound` is about the report a model run emits. -/
theorem add_absorptions (a b : Adequacy32) :
    (a + b).report.absorptions =
      (a.report.merge b.report).absorptions +
        (if absorbed (a.value + b.value) (riskUnc a b) then 1 else 0) := by
  show (Adequacy32.add a b).report.absorptions = _
  unfold Adequacy32.add
  by_cases h : absorbed (a.value + b.value) (riskUnc a b) = true <;> simp [h]

-- The flag fires on a textbook swamping — `1 + 2⁻²⁵` is `1` in binary32 — and not when the
-- uncertainty survives: `1 + 2⁻²³` is the next binary32 after `1`.
#guard absorbed 1.0 (Float32.ofScientific 298023223876953125 true 25) = true
#guard absorbed 1.0 (Float32.ofScientific 11920928955078125 true 23) = false

/-- info: 'PropertyKindCalculus.Uncertainty.Adequacy32.add_flag_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_flag_sound

end Adequacy32

end PropertyKindCalculus.Uncertainty

end Blanket
