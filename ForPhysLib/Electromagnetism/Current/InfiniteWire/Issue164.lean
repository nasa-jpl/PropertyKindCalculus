/-
# The infinite wire and issue #164 — `IccQ.about` answers by the reference

`IccQ.about` accepts two wire levels of `RadialDistanceLevel.lean`, a center and a
half-width of the same level kind, and its answer depends on the reference
(`about_depends_on_ref`): the wire is a second, independent instance of issue #164
(`IccQ.about` at a level kind). The interval that would be meaningful, a level with a gain
as half-width, is refused.

This file documents the defect. It does not repair `IccQ.about`.

A point 1 m from the wire and a point 10 m from it. "Is the second inside the interval
about the first, with the first's own level as half-width?"
-/

module

public import ForPhysLib.Electromagnetism.Current.InfiniteWire.RadialDistanceLevel
public import PropertyKindCalculus.Bounds
import all PropertyKindCalculus.Bounds

@[expose] public section

namespace ForPhysLib.Electromagnetism.Current.InfiniteWire

open PropertyKindCalculus

/-- **`IccQ.about` answers by the reference**: no re 1 m, yes re 1 cm. -/
theorem about_depends_on_ref :
    ¬ (IccQ.about (wireLevel reMetre 1 1) (wireLevel reMetre 1 1)).Mem
        (wireLevel reMetre 1 10) ∧
    (IccQ.about (wireLevel reCentimetre (1 / 100) 1) (wireLevel reCentimetre (1 / 100) 1)).Mem
        (wireLevel reCentimetre (1 / 100) 10) := by
  have h0 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h2 : Real.log (100 : ℝ) = 2 * Real.log 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log (1000 : ℝ) = 3 * Real.log 10 := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]; norm_num
  have e1 : (1 : ℝ) / (1 / 100) = 100 := by norm_num
  have e2 : (10 : ℝ) / (1 / 100) = 1000 := by norm_num
  simp only [IccQ.Mem, LowerBound.le, UpperBound.ge, IccQ.about, wireLevel_reMetre,
    wireLevel_reCentimetre, div_one, e1, e2, Real.log_one, h2, h3]
  constructor
  · intro h; linarith [h.1]
  · constructor <;> linarith

-- The meaningful interval, a level with a gain as half-width, is refused.
#check_failure IccQ.about (wireLevel reMetre 1 1) (⟨1⟩ : Quantity reMetre.gainKind ℝ)

end ForPhysLib.Electromagnetism.Current.InfiniteWire
