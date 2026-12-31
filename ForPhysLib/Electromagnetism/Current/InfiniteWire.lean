/-
# The infinite wire — a level that upstream types as a plain potential

**Source.** `Physlib/Electromagnetism/Current/InfiniteWire.lean`. Upstream defines the
potential of an infinite wire carrying a current `I` through the transverse profile
`r ↦ (-I·μ₀ / 2π) · log ‖r‖`. The logarithm is taken of a bare distance; no reference
length appears.

That makes the potential a *level* of the radial distance, with the coordinate's length
unit as its reference, and it puts upstream in the situation of issue #164
(`IccQ.about` at a level kind):

* **Upstream.** A change of length unit shifts the potential by a constant
  (`wireProfile_rescale`). Differences are unaffected (`wireProfile_sub_rescale`), which is
  why upstream's Maxwell result holds. A comparison of the *value* with a fixed bound gives
  two answers for one point (`threshold_depends_on_unit`), and no type forbids writing it.
* **Kinded.** The same reading is a `LevelKind` on radial distance (item 3-1.9), one kind
  per reference (`wireProfile_eq_level`). The certified sum of two such levels is refused;
  their difference is a gain and is independent of the reference (`gain_ref_free`).
* **The defect, reproduced.** `IccQ.about` still accepts two of these levels, and its
  answer depends on the reference (`about_depends_on_ref`): the wire is a second,
  independent instance of the issue. The level-with-gain interval that would be
  meaningful is refused.

`LevelKind` needs a role, which fixes the factor (10 or 20). A distance is neither a power
nor a root-power quantity; `rootPower` is taken here as a labelled choice, and it only
changes the constant in `wireProfile_eq_level`.
-/

module

public import Physlib.Electromagnetism.Current.InfiniteWire
public import ForPhysLib.Kinds.Space
public import PropertyKindCalculus.Level
public import PropertyKindCalculus.Bounds
public import PropertyKindCalculus.QuantityReal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import all PropertyKindCalculus.Level
import all PropertyKindCalculus.Bounds

@[expose] public section

namespace ForPhysLib.Electromagnetism.Current.InfiniteWire

open PropertyKindCalculus
open _root_.Electromagnetism _root_.Electromagnetism.TempDistElectromagneticPotential Space Distribution

/-! ## Upstream: the potential depends on the length unit -/

/-- The transverse profile of upstream's infinite-wire potential, with `k = I·μ₀`. -/
noncomputable def wireProfile (k : ℝ) (r : Space 2) : ℝ :=
  (- k / (2 * Real.pi)) * Real.log ‖r‖

/-- Upstream's first component of the vector potential is built from `wireProfile`. -/
theorem physlib_uses_wireProfile (𝓕 : FreeSpace) (I : ℝ)
    (η : SchwartzMap (Time × Space 3) ℝ) :
    (infiniteWire 𝓕 I).vectorPotential 𝓕.c η 0 =
    (constantTime <| constantSliceDist 0 <|
      distOfFunction (wireProfile (I * 𝓕.μ₀))
        (by unfold wireProfile; exact (IsDistBounded.log_norm (by norm_num)).const_mul_fun _)) η := by
  rw [infiniteWire_vectorPotential_fst]
  congr 3
  ext ε
  simp [wireProfile, distOfFunction_apply, ← MeasureTheory.integral_const_mul]
  congr 1; funext x; ring

/-- Changing the length unit by `s` shifts the potential by a constant. -/
theorem wireProfile_rescale (k : ℝ) {s : ℝ} (hs : 0 < s) {r : Space 2} (hr : r ≠ 0) :
    wireProfile k (s • r) = wireProfile k r + (- k / (2 * Real.pi)) * Real.log s := by
  have h : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  simp [wireProfile, norm_smul, abs_of_pos hs, Real.log_mul hs.ne' h]
  ring

/-- Differences of the potential do not depend on the length unit. -/
theorem wireProfile_sub_rescale (k : ℝ) {s : ℝ} (hs : 0 < s) {r r' : Space 2}
    (hr : r ≠ 0) (hr' : r' ≠ 0) :
    wireProfile k (s • r) - wireProfile k (s • r') = wireProfile k r - wireProfile k r' := by
  rw [wireProfile_rescale k hs hr, wireProfile_rescale k hs hr']; ring

/-- **One point, two answers.** A point one unit from the wire, `k > 0`: the potential is
not negative; with coordinates 100 times larger (metres to centimetres) it is negative. -/
theorem threshold_depends_on_unit {k : ℝ} (hk : 0 < k) {r : Space 2} (hr : ‖r‖ = 1) :
    ¬ wireProfile k r < 0 ∧ wireProfile k ((100 : ℝ) • r) < 0 := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  refine ⟨by simp [wireProfile, hr], ?_⟩
  rw [wireProfile_rescale k (by norm_num) hr0]
  have hlog : 0 < Real.log 100 := Real.log_pos (by norm_num)
  have hc : - k / (2 * Real.pi) < 0 := by
    have := Real.pi_pos
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  simp only [wireProfile, hr, Real.log_one, mul_zero, zero_add]
  exact mul_neg_of_neg_of_pos hc hlog

/-! ## Kinded: the potential is a level of the radial distance -/

/-- The radial distance from the wire — item 3-1.9. -/
def radialDistance : KindOfProperty := (Iso80000.Part3.radialDistance).kind

/-- The level of the radial distance re 1 m. -/
def reMetre : LevelKind := ⟨radialDistance, .rootPower, "1 m"⟩

/-- The level of the radial distance re 1 cm: same root, same role, another reference. -/
def reCentimetre : LevelKind := ⟨radialDistance, .rootPower, "1 cm"⟩

/-- The chart at `ℝ`, local to this file: `lg` is `Real.logb 10`. -/
noncomputable local instance : LogCarrier ℝ where
  exp10 x := (10 : ℝ) ^ x
  log10 := Real.logb 10
  ofNat := Nat.cast

/-- The wire level of a point at distance `d` (in metres), read against a reference of
`ref` metres. -/
noncomputable def wireLevel (lk : LevelKind) (ref d : ℝ) : Quantity lk.toKind ℝ :=
  lk.ofRoot ⟨ref⟩ ⟨d⟩

theorem wireLevel_magnitude (lk : LevelKind) (ref d : ℝ) :
    (wireLevel lk ref d).magnitude = (lk.role.factor : ℝ) * Real.logb 10 (d / ref) := by
  simp [wireLevel, LevelKind.ofRoot, LogCarrier.ofNat, LogCarrier.log10]

/-- **Upstream's potential is this level**, up to a constant factor, when the reference
is the coordinate unit. -/
theorem wireProfile_eq_level (k : ℝ) (r : Space 2) :
    wireProfile k r =
      (- k / (2 * Real.pi)) * (Real.log 10 / 20) * (wireLevel reMetre 1 ‖r‖).magnitude := by
  have h10 : Real.log 10 ≠ 0 := by
    have : 0 < Real.log 10 := Real.log_pos (by norm_num)
    exact this.ne'
  simp [wireLevel_magnitude, wireProfile, reMetre, PowerRole.factor, Real.logb]
  field_simp

/-- The two references are two kinds. -/
theorem reMetre_ne_reCentimetre : reMetre.toKind ≠ reCentimetre.toKind := by decide

-- Two wire levels do not add: the certified sum does not form.
#check_failure fun (x y : Quantity reMetre.toKind ℝ) =>
  Quantity.add DifferenceKind.ofScale x y

/-- **The difference of two wire levels is a gain, and it has no reference.** -/
theorem gain_ref_free {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    (reMetre.sub (wireLevel reMetre 1 d₁) (wireLevel reMetre 1 d₂)).magnitude =
    (reCentimetre.sub (wireLevel reCentimetre (1 / 100) d₁)
      (wireLevel reCentimetre (1 / 100) d₂)).magnitude := by
  simp only [LevelKind.sub_magnitude, wireLevel_magnitude, reMetre, reCentimetre]
  have e₁ : d₁ / (1 / 100) = d₁ * 100 := by ring
  have e₂ : d₂ / (1 / 100) = d₂ * 100 := by ring
  rw [e₁, e₂, div_one, div_one, Real.logb_mul h₁.ne' (by norm_num),
    Real.logb_mul h₂.ne' (by norm_num)]
  ring

/-! ## The defect of issue #164, on the wire

A point 1 m from the wire and a point 10 m from it. "Is the second inside the interval
about the first, with the first's own level as half-width?" -/

private theorem logb_ten_pow (n : ℕ) : Real.logb 10 ((10 : ℝ) ^ n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **`IccQ.about` answers by the reference**: no re 1 m, yes re 1 cm. -/
theorem about_depends_on_ref :
    ¬ (IccQ.about (wireLevel reMetre 1 1) (wireLevel reMetre 1 1)).Mem
        (wireLevel reMetre 1 10) ∧
    (IccQ.about (wireLevel reCentimetre (1 / 100) 1) (wireLevel reCentimetre (1 / 100) 1)).Mem
        (wireLevel reCentimetre (1 / 100) 10) := by
  have h1 : Real.logb 10 (10 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have h2 : Real.logb 10 (100 : ℝ) = 2 := by
    have := logb_ten_pow 2; norm_num at this; exact this
  have h3 : Real.logb 10 (1000 : ℝ) = 3 := by
    have := logb_ten_pow 3; norm_num at this; exact this
  have e1 : (1 : ℝ) / (1 / 100) = 100 := by norm_num
  have e2 : (10 : ℝ) / (1 / 100) = 1000 := by norm_num
  simp only [IccQ.Mem, LowerBound.le, UpperBound.ge, IccQ.about,
    wireLevel_magnitude, reMetre, reCentimetre, PowerRole.factor, div_one, e1, e2,
    Real.logb_one, h1, h2, h3]
  norm_num

-- The meaningful interval, a level with a gain as half-width, is refused.
#check_failure IccQ.about (wireLevel reMetre 1 1) (⟨20⟩ : Quantity reMetre.gainKind ℝ)

end ForPhysLib.Electromagnetism.Current.InfiniteWire
