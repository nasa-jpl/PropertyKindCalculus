/-
# The infinite wire and issue #164 — `IccQ.about` answers by the reference

`IccQ.about` accepts two wire levels of `RadialDistanceLevel.lean`, a center and a
half-width of the same level kind, and its answer depends on the reference
(`about_depends_on_ref`): the wire is a second, independent instance of issue #164
(`IccQ.about` at a level kind). The interval that would be meaningful, a level with a gain
as half-width, is refused.

This file documents the defect. It does not repair `IccQ.about`.

The two points are named radial distances (`metre`, `tenMetres`), and so are the two
references (`metre`, `centimetre`). "Is the point at 10 m inside the interval about the
point at 1 m, with that point's own level as half-width?"
-/

module

public import ForPhysLib.Electromagnetism.Current.InfiniteWire.RadialDistanceLevel
public import PropertyKindCalculus.Bounds
import all PropertyKindCalculus.Bounds

@[expose] public section

namespace ForPhysLib.Electromagnetism.Current.InfiniteWire

open PropertyKindCalculus

/-! ## The four levels of the experiment

Each is built by `wireLevel` from two of the named radial distances; its value is a
theorem. -/

/-- The point at 1 m, re 1 m: level 0. -/
theorem wireLevel_metre_reMetre : (wireLevel reMetre metre metre).magnitude = 0 := by
  simp [metre]

/-- The point at 10 m, re 1 m: level `ln 10`. -/
theorem wireLevel_tenMetres_reMetre :
    (wireLevel reMetre metre tenMetres).magnitude = Real.log 10 := by
  simp [metre, tenMetres]

/-- The point at 1 m, re 1 cm: level `ln 100`. -/
theorem wireLevel_metre_reCentimetre :
    (wireLevel reCentimetre centimetre metre).magnitude = Real.log 100 := by
  simp [centimetre, metre]

/-- The point at 10 m, re 1 cm: level `ln 1000`. -/
theorem wireLevel_tenMetres_reCentimetre :
    (wireLevel reCentimetre centimetre tenMetres).magnitude = Real.log 1000 := by
  rw [wireLevel_reCentimetre]
  norm_num [centimetre, tenMetres]

/-- **`IccQ.about` answers by the reference**: no re 1 m, yes re 1 cm. The center and the
half-width are the level of the point at 1 m, the point tested is the one at 10 m. -/
theorem about_depends_on_ref :
    ¬ (IccQ.about (wireLevel reMetre metre metre) (wireLevel reMetre metre metre)).Mem
        (wireLevel reMetre metre tenMetres) ∧
    (IccQ.about (wireLevel reCentimetre centimetre metre)
        (wireLevel reCentimetre centimetre metre)).Mem
      (wireLevel reCentimetre centimetre tenMetres) := by
  have h0 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h2 : Real.log (100 : ℝ) = 2 * Real.log 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log (1000 : ℝ) = 3 * Real.log 10 := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]; norm_num
  simp only [IccQ.Mem, LowerBound.le, UpperBound.ge, IccQ.about, wireLevel_metre_reMetre,
    wireLevel_tenMetres_reMetre, wireLevel_metre_reCentimetre,
    wireLevel_tenMetres_reCentimetre, h2, h3]
  constructor
  · intro h; linarith [h.1]
  · constructor <;> linarith

-- The meaningful interval, a level with a gain as half-width, is refused.
#check_failure fun (g : Quantity reMetre.gainKind ℝ) =>
  IccQ.about (wireLevel reMetre metre metre) g

end ForPhysLib.Electromagnetism.Current.InfiniteWire
