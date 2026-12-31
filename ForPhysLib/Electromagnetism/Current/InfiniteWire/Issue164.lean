/-
# The infinite wire and issue #164 — regression for a level used as a half-width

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

-- Both presentations of the former counterexample must be rejected.
#check_failure (IccQ.about (wireLevel reMetre metre metre)
  (wireLevel reMetre metre metre)).Mem (wireLevel reMetre metre tenMetres)
#check_failure (IccQ.about (wireLevel reCentimetre centimetre metre)
  (wireLevel reCentimetre centimetre metre)).Mem (wireLevel reCentimetre centimetre tenMetres)
#check_failure fun (c : Quantity reMetre.toKind ℝ) => reMetre.about c c

#check fun (g : Quantity reMetre.gainKind ℝ) =>
  reMetre.about (wireLevel reMetre metre metre) g

end ForPhysLib.Electromagnetism.Current.InfiniteWire
