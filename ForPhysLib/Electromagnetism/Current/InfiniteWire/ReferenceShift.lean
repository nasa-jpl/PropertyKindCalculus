/-
# Issue #164 — separate a proof citation from the scope of a claim

The baseline and the first mutant have the same type. The second mutant
retains the citation of `gain_ref_free_of_shift` at zero only. Retention
means a reference in the proof term. The lemma is logically dispensable
in both proofs. The hypothesis that the gain half-width is unchanged
still matters, even at zero.

These are changes of reference within a chart, with the same additive
shift for both readings. No conversion between charts is assumed.
-/

module

public import ForPhysLib.Electromagnetism.Current.InfiniteWire.Issue164
import all PropertyKindCalculus.Bounds

@[expose] public section

namespace ForPhysLib.Electromagnetism.Current.InfiniteWire.ReferenceShift

open PropertyKindCalculus

variable {R : Type} {k k' : LevelKind}

/-- The gain between the two levels has the same reading in either presentation. -/
theorem gain_ref_free_of_shift [AddCommGroup R] {d : R}
    {c x : Quantity k.toKind R} {c' x' : Quantity k'.toKind R}
    (hc : c'.magnitude = c.magnitude - d) (hx : x'.magnitude = x.magnitude - d) :
    (k'.sub x' c').magnitude = (k.sub x c).magnitude := by
  rw [LevelKind.sub_magnitude, LevelKind.sub_magnitude, hc, hx, sub_sub_sub_cancel_right]

/-- The endpoint test of #164, with a gain as half-width. -/
def AtShift (R : Type) [Sub R] [Add R] [LE R] (k k' : LevelKind) (d : R) : Prop :=
  ∀ (c x : Quantity k.toKind R) (g : Quantity k.gainKind R)
    (c' x' : Quantity k'.toKind R) (g' : Quantity k'.gainKind R),
    c'.magnitude = c.magnitude - d → g'.magnitude = g.magnitude →
    x'.magnitude = x.magnitude - d →
    ((c.magnitude - g.magnitude ≤ x.magnitude ∧ x.magnitude ≤ c.magnitude + g.magnitude) ↔
     (c'.magnitude - g'.magnitude ≤ x'.magnitude ∧ x'.magnitude ≤ c'.magnitude + g'.magnitude))

section
variable [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]

private theorem endpoints (c x : Quantity k.toKind R) (g : Quantity k.gainKind R) :
    (c.magnitude - g.magnitude ≤ x.magnitude ∧ x.magnitude ≤ c.magnitude + g.magnitude) ↔
    ((k.sub c x).magnitude ≤ g.magnitude ∧ (k.sub x c).magnitude ≤ g.magnitude) := by
  rw [LevelKind.sub_magnitude, LevelKind.sub_magnitude]
  exact and_congr sub_le_comm sub_le_iff_le_add'.symm

/-- Baseline. Both directed gains are independent of the reference. -/
theorem gain_halfWidth_agrees (d : R) : AtShift R k k' d := by
  intro c x g c' x' g' hc hg hx
  rw [endpoints c x g, endpoints c' x' g', gain_ref_free_of_shift hx hc,
    gain_ref_free_of_shift hc hx, hg]

/-- First mutant. Same statement, direct cancellation without the named lemma. -/
theorem without_citation (d : R) : AtShift R k k' d := by
  intro c x g c' x' g' hc hg hx
  rw [endpoints c x g, endpoints c' x' g']
  simp only [LevelKind.sub_magnitude, hc, hx, hg, sub_sub_sub_cancel_right]

/-- Second mutant. Same citation, only the identity change of reference. -/
theorem zero_only : AtShift R k k' 0 := by
  intro c x g c' x' g' hc hg hx
  rw [endpoints c x g, endpoints c' x' g', gain_ref_free_of_shift hx hc,
    gain_ref_free_of_shift hc hx, hg]

end

-- Even at zero, changing the gain from 0 to 1 admits the point 1 about 0.
example : ¬ ((0 - (0 : Int) ≤ 1 ∧ 1 ≤ 0 + (0 : Int)) ↔
    (0 - (1 : Int) ≤ 1 ∧ 1 ≤ 0 + (1 : Int))) := by decide

-- The defective level-as-width operation also passes the zero-shift test.
example (c h x : Quantity k.toKind Int) (c' h' x' : Quantity k'.toKind Int)
    (hc : c'.magnitude = c.magnitude - 0) (hh : h'.magnitude = h.magnitude - 0)
    (hx : x'.magnitude = x.magnitude - 0) :
    (IccQ.about c h).Mem x ↔ (IccQ.about c' h').Mem x' := by
  simp only [IccQ.Mem, LowerBound.le, UpperBound.ge, IccQ.about_lo, IccQ.about_hi]
  omega

private def power : KindOfProperty := { id := "power", scale := .ratio }
private def dBm : LevelKind := ⟨power, .power, "1 mW"⟩
private def dBW : LevelKind := ⟨power, .power, "1 W"⟩

-- The fixed consumer accepts either full proof. Check the zero instance
-- separately so a missing or ill-typed declaration cannot pass unnoticed.
example : ∀ d : Int, AtShift Int dBm dBW d := gain_halfWidth_agrees
example : ∀ d : Int, AtShift Int dBm dBW d := without_citation
example : AtShift Int dBm dBW 0 := zero_only
#check_failure (zero_only (k := dBm) (k' := dBW) (R := Int) :
  ∀ d : Int, AtShift Int dBm dBW d)

-- 1 W and 100 W read 30 and 50 dBm, or 0 and 20 dBW.
example (g : Int) :
    (30 - g ≤ 50 ∧ 50 ≤ 30 + g) ↔ (0 - g ≤ 20 ∧ 20 ≤ 0 + g) :=
  gain_halfWidth_agrees (k := dBm) (k' := dBW) (30 : Int)
    ⟨30⟩ ⟨50⟩ ⟨g⟩ ⟨0⟩ ⟨20⟩ ⟨g⟩ (by decide) rfl (by decide)

-- From centimetres to metres the reading decreases by ln 100.
private theorem wire_shift {r : ℝ} (hr : 0 < r) :
    (wireLevel reMetre 1 r).magnitude =
      (wireLevel reCentimetre (1 / 100) r).magnitude - Real.log 100 := by
  rw [wireLevel_reMetre, wireLevel_reCentimetre, div_one,
    show r / (1 / 100) = r * 100 by ring, Real.log_mul hr.ne' (by norm_num)]
  ring

-- The same two radii as about_depends_on_ref, now with a gain half-width.
example (g : ℝ) :
    (Real.log (1 / (1 / 100)) - g ≤ Real.log (10 / (1 / 100)) ∧
      Real.log (10 / (1 / 100)) ≤ Real.log (1 / (1 / 100)) + g) ↔
    (Real.log 1 - g ≤ Real.log 10 ∧ Real.log 10 ≤ Real.log 1 + g) := by
  simpa only [wireLevel_reMetre, wireLevel_reCentimetre, div_one] using
    gain_halfWidth_agrees (k := reCentimetre) (k' := reMetre) (Real.log 100)
      (wireLevel reCentimetre (1 / 100) 1) (wireLevel reCentimetre (1 / 100) 10) ⟨g⟩
      (wireLevel reMetre 1 1) (wireLevel reMetre 1 10) ⟨g⟩
      (wire_shift (by norm_num)) rfl (wire_shift (by norm_num))

end ForPhysLib.Electromagnetism.Current.InfiniteWire.ReferenceShift
