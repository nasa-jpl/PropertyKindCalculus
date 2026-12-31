/-
# The infinite wire, kinded — the potential is a level of the radial distance

The reading of `UnitDependence.lean` is a `LevelKind` on radial distance (item 3-1.9) with
the natural-logarithm chart, one kind per reference (`reMetre_ne_reCentimetre`). Upstream's
profile is the constant `-I·μ₀ / 2π` times that level, exactly (`wireProfile_eq_level`).

A distance is neither a power nor a root-power quantity, so this level is not a decibel
level. It is the plain chart `LevelChart.natural` (`ln`, factor 1), the case of Dybkær
§12.6 Note 6 and of ISO 80000-3 item 3-25, and this potential is the example for which
`LevelKind` was generalized beyond the two decibel roles.

What the kind refuses and what it licenses: the certified sum of two wire levels does not
form, nor does their energetic sum (`reMetre_not_isEnergetic`); their difference is a
gain and is independent of the reference (`gain_ref_free`).
-/

module

public import ForPhysLib.Electromagnetism.Current.InfiniteWire.UnitDependence
public import ForPhysLib.Kinds.Space
public import PropertyKindCalculus.Level
public import PropertyKindCalculus.LevelReal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import all PropertyKindCalculus.Level

@[expose] public section

namespace ForPhysLib.Electromagnetism.Current.InfiniteWire

open PropertyKindCalculus

/-- The radial distance from the wire — item 3-1.9. -/
def radialDistance : KindOfProperty := (Iso80000.Part3.radialDistance).kind

/-- The level of the radial distance re 1 m. -/
def reMetre : LevelKind := ⟨radialDistance, .natural, "1 m"⟩

/-- The level of the radial distance re 1 cm: same root, same chart, another reference. -/
def reCentimetre : LevelKind := ⟨radialDistance, .natural, "1 cm"⟩

/-! ## The radial distances of the experiments

The only numbers entered in these files: named quantities of the root kind, with
magnitudes in metres. Every level below is built from them. -/

/-- One centimetre: the reference of `reCentimetre`. -/
noncomputable def centimetre : Quantity radialDistance ℝ := ⟨1 / 100⟩

/-- One metre: the reference of `reMetre`. -/
noncomputable def metre : Quantity radialDistance ℝ := ⟨1⟩

/-- Ten metres. -/
noncomputable def tenMetres : Quantity radialDistance ℝ := ⟨10⟩

theorem centimetre_pos : 0 < centimetre.magnitude := by simp [centimetre]

theorem metre_pos : 0 < metre.magnitude := by simp [metre]

theorem tenMetres_pos : 0 < tenMetres.magnitude := by simp [tenMetres]

/-- The radial distance of a point of the transverse plane from the wire, with upstream's
coordinates read in metres. -/
noncomputable def radialDistanceOf (r : Space 2) : Quantity radialDistance ℝ := ⟨‖r‖⟩

/-- The wire level of a point at radial distance `d`, read against the reference `ref`. -/
noncomputable def wireLevel (lk : LevelKind) (ref d : Quantity lk.root ℝ) :
    Quantity lk.toKind ℝ :=
  lk.ofRoot ref d

@[simp] theorem wireLevel_reMetre (ref d : Quantity radialDistance ℝ) :
    (wireLevel reMetre ref d).magnitude = Real.log (d.magnitude / ref.magnitude) := by
  simp [wireLevel, LevelKind.ofRoot, LogCarrier.ofNat, LogCarrier.logAt, LogCarrier.ln,
    reMetre, LevelChart.factor, LevelChart.base]

@[simp] theorem wireLevel_reCentimetre (ref d : Quantity radialDistance ℝ) :
    (wireLevel reCentimetre ref d).magnitude = Real.log (d.magnitude / ref.magnitude) := by
  simp [wireLevel, LevelKind.ofRoot, LogCarrier.ofNat, LogCarrier.logAt, LogCarrier.ln,
    reCentimetre, LevelChart.factor, LevelChart.base]

/-- **Upstream's potential is this level** times the constant `-k / 2π`, when the
reference is the coordinate unit. -/
theorem wireProfile_eq_level (k : ℝ) (r : Space 2) :
    wireProfile k r =
      (- k / (2 * Real.pi)) * (wireLevel reMetre metre (radialDistanceOf r)).magnitude := by
  simp [wireProfile, metre, radialDistanceOf]

/-- The wire level is not a decibel level: its energetic sum does not form. -/
theorem reMetre_not_isEnergetic : ¬ reMetre.chart.IsEnergetic := by decide

/-- The two references are two kinds. -/
theorem reMetre_ne_reCentimetre : reMetre.toKind ≠ reCentimetre.toKind := by decide

-- Two wire levels do not add: the certified sum does not form.
#check_failure fun (x y : Quantity reMetre.toKind ℝ) =>
  Quantity.add DifferenceKind.ofScale x y

-- Nor do they combine energetically: that sum is for decibel levels.
#check_failure fun (x y : Quantity reMetre.toKind ℝ) => reMetre.combineEnergetic x y

/-- **The change of reference from 1 m to 1 cm is a level**: every reading re 1 cm is the
reading re 1 m, lowered by the level of the centimetre re 1 m. -/
theorem wireLevel_reCentimetre_eq_sub {d : Quantity radialDistance ℝ}
    (hd : 0 < d.magnitude) :
    (wireLevel reCentimetre centimetre d).magnitude =
      (wireLevel reMetre metre d).magnitude -
        (wireLevel reMetre metre centimetre).magnitude :=
  LevelKind.ofRoot_shift radialDistance .natural "1 m" "1 cm" metre_pos centimetre_pos hd

/-- **The difference of two wire levels is a gain, and it has no reference.** -/
theorem gain_ref_free {d₁ d₂ : Quantity radialDistance ℝ}
    (h₁ : 0 < d₁.magnitude) (h₂ : 0 < d₂.magnitude) :
    (reMetre.sub (wireLevel reMetre metre d₁) (wireLevel reMetre metre d₂)).magnitude =
    (reCentimetre.sub (wireLevel reCentimetre centimetre d₁)
      (wireLevel reCentimetre centimetre d₂)).magnitude := by
  rw [LevelKind.sub_magnitude, LevelKind.sub_magnitude, wireLevel_reCentimetre_eq_sub h₁,
    wireLevel_reCentimetre_eq_sub h₂]
  ring

end ForPhysLib.Electromagnetism.Current.InfiniteWire
