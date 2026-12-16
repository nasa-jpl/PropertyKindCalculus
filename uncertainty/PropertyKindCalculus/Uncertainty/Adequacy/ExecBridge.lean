/-
`PropertyKindCalculus.Uncertainty.Adequacy.ExecBridge` — the **executable↔spec bridge** for the
adequacy layer (Stage 3.3, `UNCERTAINTY.md` §6).

The adequacy story so far has two mirrored halves that never met in a proof:

  * a **specification** over `ℝ` — `Grid`/`Absorption`/`Soundness` (A1/A3) and `Fp32Grounding`
    (the genuine binary32 `round32`/`ulp32`), all `noncomputable`; and
  * an **executable** carrier — `Adequacy.lean`'s swamping/cancellation checks, which compute over
    Lean's host `Float`.

Lean's host `Float` is binary64 — on the pinned toolchain a structure over core's `Float.Model`, so its
arithmetic has a specification — but it is not the float32 this verdict is about, and `Float.log2`/
`Float.exp2` are `opaque` externs with no model clause, so no theorem relates the host `Float` verdict
to `ulp32`. Stage 3.3 therefore *states* the certified check on the **computable** `IEEE32Exec`
word (FloatLib's `ExecFloat.Binary 8 23`), where every
operation is "decode → exact dyadic → round once" and is provably `round32` of the exact real result.
The residual `Float32 ↔ IEEE32Exec` step is a FloatLib theorem over Lean's logical model of
`Float32`, for finite operands (`ExecFloat.Binary.toModel_ofFloat32_add_of_isFinite` and its
siblings, axiom profile `[propext, Classical.choice, Quot.sound]`); what stays trusted is that the
compiled runtime primitives agree with that logical model — the honest, irreducible hardware trust
boundary. `Adequacy32` closes the bridge from the runtime side: the `Float32` adequacy carrier's flag
is proved to be this very verdict (`Adequacy32.add_flag_sound`, through FloatLib's
`ofFloat32_add_of_isFinite` and `exec_verdict_sound` below).

This module defines the executable ULP query over FloatLib's `ExecFloat.Binary 8 23` (the
*partial* `ulpExp? : IEEE32Exec → Option Int`, `none` on NaNs and infinities rather than an
artificial spacing), takes the absorption test `isAddAbsorbed` from TorchLean's `Verify/Floats/IEEE754`,
and states the capstone:

  * `exec_ulp_grounds` / `exec_half_ulp_grounds` — when the *executable* ULP query answers
    (`ulpExp? x = some k`, with `k` computed from the bit pattern by `Nat.log2` + `fexp32`), `2^k`
    is exactly the specified `ulp32` / `eps32` of the decoded value — and the query answers on
    precisely the finite fragment (`ulpExp?_isSome`). The `eps32` form is the very half-ulp
    threshold `Soundness.AbsorptionFlag` uses.
  * **A3/A1 executable — `exec_verdict_sound`.** The kernel's absorption verdict `isAddAbsorbed s δ` (the
    float32 sum is unchanged) *certifies* the specification's absorption: the exact real sum rounds
    back to `s` under `round32`. This is the executable image of `Soundness.verdict_sound`'s flag⟹lost
    direction, realized at the genuine binary32 rounding rather than the abstract uniform grid — the
    computed verdict is provably the specified one, on the finite fragment. Its one finiteness
    hypothesis is the executable check `isFinite (ExecFloat.add s δ)`: a finite executable sum
    forces finite operands, so a kernel driver discharges the theorem by running `isFinite` and
    `isAddAbsorbed` (the dyadic decoding witnesses are recovered, not assumed).

Proved sorry-free; the executable side is exercised (`#eval`/`#guard`) in the `AdequacyExecBridge`
example. Mathlib- and TorchLean-backed.
-/

module

public import PropertyKindCalculus.Uncertainty.Adequacy.Soundness
public import PropertyKindCalculus.Uncertainty.Adequacy.Fp32Grounding
public import TorchLean.Verify.Floats.IEEE754

@[expose] public section Blanket

namespace PropertyKindCalculus.Uncertainty.Adequacy

open PropertyKindCalculus.Fp32 (FP32)
open PropertyKindCalculus.Fp32
open TorchLean.IEEE754
open FloatLib.Floats (ExecFloat)
open FloatLib.Floats.ExecFloat.Binary (isFinite toModel)
open FloatLib.Floats.Formats.Flocq (bpow)
open FloatLib.Numerics (binaryRadix)
open FloatLib.Floats.Formats.Flocq (ulp cexp ulp_zero_flt)
open FloatLib.Floats.Formats.BinaryInterchange (Model FloatFormat)

/-- ULP exponent of a finite binary32 word, including the subnormal spacing at zero. -/
def ulpExp? (x : ExecFloat.Binary 8 23) : Option Int :=
  match (toModel x).toDyadic? with
  | some d =>
      some (if d.significand = 0 then -149
        else fexp32 (Int.ofNat d.significand.log2 + d.exponent + 1))
  | none => none

/-- ULP queries succeed precisely on finite words. -/
@[simp] theorem ulpExp?_isSome (x : ExecFloat.Binary 8 23) :
    (ulpExp? x).isSome = isFinite x := by
  change (ulpExp? x).isSome = Model.isFinite (toModel x)
  rw [← Model.toDyadic?_isSome_eq_isFinite]
  cases hd : (toModel x).toDyadic? <;> simp [ulpExp?, hd]

/-- A successful ULP query gives the exact real spacing at the decoded value. -/
theorem bpow_eq_ulp_of_ulpExp?_eq_some {x : ExecFloat.Binary 8 23} {k : Int}
    (hx : ulpExp? x = some k) :
    bpow binaryRadix k = ulp32 (toModel x).toReal := by
  cases hd : (toModel x).toDyadic? with
  | none => simp [ulpExp?, hd] at hx
  | some d =>
      have hxreal : (toModel x).toReal = d.toReal := by rw [Model.toReal_eq, hd]
      simp only [ulpExp?, hd, Option.some.injEq] at hx
      subst hx
      rw [hxreal]
      by_cases hm : d.significand = 0
      · have hz : d.toReal = 0 := by
          have h := Model.Dyadic.abs_toReal d
          rw [hm, Nat.cast_zero, zero_mul] at h
          exact abs_eq_zero.mp h
        simp only [hm, ↓reduceIte, hz]
        exact (ulp32_zero).symm
      · have hpos : 0 < |d.toReal| := by
          rw [Model.Dyadic.abs_toReal]
          exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) (bpow.pos binaryRadix d.exponent)
        have hne : d.toReal ≠ 0 := abs_pos.mp hpos
        simp only [hm, ↓reduceIte]
        change _ = ulp binaryRadix fexp32 d.toReal
        rw [ulp.of_ne_zero binaryRadix fexp32 d.toReal hne]
        simp only [cexp]
        rw [Model.Dyadic.magnitude_toReal d hm]

/-- **The executable ULP is the specified ULP.** When the bit-level ULP query answers —
`ulpExp? x = some k`, with `k` computed directly from `x`'s decoded dyadic payload with `Nat.log2`
and the integer exponent selector `fexp32`; it answers on exactly the finite fragment
(`ulpExp?_isSome`) — then `2^k` reproduces exactly the real, `noncomputable` `ulp32 (toReal x)`.
The first half of the "`Float.ulp` matching `ulp32`" the Stage-3.3 plan asks for, on the
certifiable `IEEE32Exec` model rather than opaque host `Float`. -/
theorem exec_ulp_grounds {x : ExecFloat.Binary 8 23} {k : Int} (hk : ulpExp? x = some k) :
    bpow binaryRadix k = ulp32 (toModel x).toReal :=
  bpow_eq_ulp_of_ulpExp?_eq_some hk

/-- **The executable half-ULP is the specified half-ULP.** `eps32` is the threshold `AbsorptionFlag`
compares an operand's uncertainty against; here it is recovered from the executable `ulpExp?`
answer. -/
theorem exec_half_ulp_grounds {x : ExecFloat.Binary 8 23} {k : Int} (hk : ulpExp? x = some k) :
    bpow binaryRadix k / 2 = eps32 (toModel x).toReal := by
  rw [exec_ulp_grounds hk]

/-- **A3/A1 at the executable binary32 kernel — Stage 3.3.** When the executable kernel reports an
operand absorbed (`isAddAbsorbed s δ = true`, i.e. the float32 sum equals `s` unchanged), the specification
*agrees*: the exact real sum rounds back to `toReal s` under `round32`. This is the executable image
of `Soundness.verdict_sound`'s flag ⟹ contribution-lost direction — the abstract grid `gridRound u`
replaced by the genuine binary32 rounding `round32` — so the *computed* adequacy verdict is provably
the *specified* one, on the finite fragment. The one finiteness hypothesis is the executable
check `isFinite (ExecFloat.add s δ)`: a finite executable sum already forces finite operands, so
a kernel driver discharges the whole theorem by running `isFinite` and `isAddAbsorbed`. -/
theorem exec_verdict_sound {s δ : ExecFloat.Binary 8 23}
    (hfin : isFinite (ExecFloat.add s δ) = true) (hverdict : isAddAbsorbed s δ = true) :
    round32 ((toModel s).toReal + (toModel δ).toReal) = (toModel s).toReal := by
  have h := roundAt_add_eq_left_of_isAddAbsorbed hfin hverdict
  exact h

end PropertyKindCalculus.Uncertainty.Adequacy

end Blanket
