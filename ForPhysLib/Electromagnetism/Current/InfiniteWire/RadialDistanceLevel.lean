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
public import PropertyKindCalculus.QuantityReal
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

/-- The charts at `ℝ`, in scope inside this namespace only. -/
noncomputable scoped instance : LogCarrier ℝ where
  exp10 x := (10 : ℝ) ^ x
  log10 := Real.logb 10
  ln := Real.log
  log2 := Real.logb 2
  ofNat := Nat.cast

/-- The wire level of a point at distance `d` (in metres), read against a reference of
`ref` metres. -/
noncomputable def wireLevel (lk : LevelKind) (ref d : ℝ) : Quantity lk.toKind ℝ :=
  lk.ofRoot ⟨ref⟩ ⟨d⟩

@[simp] theorem wireLevel_reMetre (ref d : ℝ) :
    (wireLevel reMetre ref d).magnitude = Real.log (d / ref) := by
  simp [wireLevel, LevelKind.ofRoot, LogCarrier.ofNat, LogCarrier.logAt, LogCarrier.ln,
    reMetre, LevelChart.factor, LevelChart.base]

@[simp] theorem wireLevel_reCentimetre (ref d : ℝ) :
    (wireLevel reCentimetre ref d).magnitude = Real.log (d / ref) := by
  simp [wireLevel, LevelKind.ofRoot, LogCarrier.ofNat, LogCarrier.logAt, LogCarrier.ln,
    reCentimetre, LevelChart.factor, LevelChart.base]

/-- **Upstream's potential is this level** times the constant `-k / 2π`, when the
reference is the coordinate unit. -/
theorem wireProfile_eq_level (k : ℝ) (r : Space 2) :
    wireProfile k r = (- k / (2 * Real.pi)) * (wireLevel reMetre 1 ‖r‖).magnitude := by
  simp [wireProfile]

/-- The wire level is not a decibel level: its energetic sum does not form. -/
theorem reMetre_not_isEnergetic : ¬ reMetre.chart.IsEnergetic := by decide

/-- The two references are two kinds. -/
theorem reMetre_ne_reCentimetre : reMetre.toKind ≠ reCentimetre.toKind := by decide

-- Two wire levels do not add: the certified sum does not form.
#check_failure fun (x y : Quantity reMetre.toKind ℝ) =>
  Quantity.add DifferenceKind.ofScale x y

-- Nor do they combine energetically: that sum is for decibel levels.
#check_failure fun (x y : Quantity reMetre.toKind ℝ) => reMetre.combineEnergetic x y

/-- **The difference of two wire levels is a gain, and it has no reference.** -/
theorem gain_ref_free {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    (reMetre.sub (wireLevel reMetre 1 d₁) (wireLevel reMetre 1 d₂)).magnitude =
    (reCentimetre.sub (wireLevel reCentimetre (1 / 100) d₁)
      (wireLevel reCentimetre (1 / 100) d₂)).magnitude := by
  simp only [LevelKind.sub_magnitude, wireLevel_reMetre, wireLevel_reCentimetre]
  have e₁ : d₁ / (1 / 100) = d₁ * 100 := by ring
  have e₂ : d₂ / (1 / 100) = d₂ * 100 := by ring
  rw [e₁, e₂, div_one, div_one, Real.log_mul h₁.ne' (by norm_num),
    Real.log_mul h₂.ne' (by norm_num)]
  ring

end ForPhysLib.Electromagnetism.Current.InfiniteWire
