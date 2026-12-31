/-
# The infinite wire, upstream — the potential depends on the length unit

**Source.** `Physlib/Electromagnetism/Current/InfiniteWire.lean`. Upstream's transverse
profile is `r ↦ (-I·μ₀ / 2π) · log ‖r‖`: the logarithm of a bare distance, with no
reference length.

A change of length unit shifts the potential by a constant (`wireProfile_rescale`).
Differences are unaffected (`wireProfile_sub_rescale`), which is why upstream's Maxwell
result holds. A comparison of the *value* with a fixed bound gives two answers for one
point (`threshold_depends_on_unit`), and no type forbids writing it.

Nothing of PKC is used here: the experiment is on upstream's definition alone.
-/

module

public import Physlib.Electromagnetism.Current.InfiniteWire

@[expose] public section

namespace ForPhysLib.Electromagnetism.Current.InfiniteWire

open _root_.Electromagnetism _root_.Electromagnetism.TempDistElectromagneticPotential Space Distribution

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

end ForPhysLib.Electromagnetism.Current.InfiniteWire
