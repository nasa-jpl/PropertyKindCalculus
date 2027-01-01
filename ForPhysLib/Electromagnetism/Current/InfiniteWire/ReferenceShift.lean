/-
# Issue #164 — separate a proof citation from the scope of a claim

The baseline and the first mutant have the same type. The second mutant
retains the citation of `gain_ref_free_of_shift` at zero only. Retention
means a reference in the proof term. The lemma is logically dispensable
in both proofs. The hypothesis that the gain half-width is unchanged
still matters, even at zero.

The algebraic statement `AtShift` assumes a common additive shift. It
does not constrain the two level kinds. In the physical examples,
`ofRoot_shift` derives that shift for positive quantities with the same
root and chart. No conversion between charts is assumed.

The three proofs live beside the wire experiment because they use
Mathlib's ordered groups, which the PKC core does not import. The core
states the requirement itself for every `LawfulExtentCarrier`
(`LevelKind.about_ref_free`, an instance of `ExtentKind.mem_about_add`).
`PropertyKindCalculus.BoundsReal` shows that every ordered additive
commutative group is one, and `about_ref_free` below is its corollary.
-/

module

public import ForPhysLib.Electromagnetism.Current.InfiniteWire.Issue164
public import PropertyKindCalculus.BoundsReal
import all PropertyKindCalculus.Bounds
import all PropertyKindCalculus.Level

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

/-- `LevelKind.about_ref_free` of the core, with the change of reference written as a
subtraction, the form `ofRoot_shift` gives it. -/
theorem about_ref_free (d : R)
    (c x : Quantity k.toKind R) (g : Quantity k.gainKind R)
    (c' x' : Quantity k'.toKind R) (g' : Quantity k'.gainKind R)
    (hc : c'.magnitude = c.magnitude - d) (hg : g'.magnitude = g.magnitude)
    (hx : x'.magnitude = x.magnitude - d) :
    (k.about c g).Mem x ↔ (k'.about c' g').Mem x' := by
  exact LevelKind.about_ref_free d c x g c' x' g' (sub_eq_iff_eq_add.mp hc.symm) hg
    (sub_eq_iff_eq_add.mp hx.symm)

-- `AtShift` states the two endpoint inequalities of that membership.
example (d : R) : AtShift R k k' d := by
  intro c x g c' x' g' hc hg hx
  rw [← LevelKind.mem_about, ← LevelKind.mem_about]
  exact about_ref_free d c x g c' x' g' hc hg hx

end

-- The old endpoint calculation also passes the zero-shift test.
private def oldTest (c h x : Quantity k.toKind Int) : Prop :=
  c.magnitude - h.magnitude ≤ x.magnitude ∧ x.magnitude ≤ c.magnitude + h.magnitude

example (c h x : Quantity k.toKind Int) (c' h' x' : Quantity k'.toKind Int)
    (hc : c'.magnitude = c.magnitude - 0) (hh : h'.magnitude = h.magnitude - 0)
    (hx : x'.magnitude = x.magnitude - 0) :
    oldTest c h x ↔ oldTest c' h' x' := by
  unfold oldTest
  omega

/-! ## Instances

The only numbers entered are quantities of the root kind. Every level is built from them with
`LevelKind.ofRoot`. Each tolerance is a typed gain. -/

private def Within [Add R] [Sub R] [LE R] (c : Quantity k.toKind R) (g : Quantity k.gainKind R)
    (x : Quantity k.toKind R) : Prop := (k.about c g).Mem x

/-- Changing the reference within one root and chart lowers every reading by the level of
the new reference re the old one. -/
private theorem ofRoot_shift (root : KindOfProperty) (chart : LevelChart) (s s' : String)
    {ref ref' p : Quantity root ℝ} (h : 0 < ref.magnitude) (h' : 0 < ref'.magnitude)
    (hp : 0 < p.magnitude) :
    ((⟨root, chart, s'⟩ : LevelKind).ofRoot ref' p).magnitude =
      ((⟨root, chart, s⟩ : LevelKind).ofRoot ref p).magnitude -
        ((⟨root, chart, s⟩ : LevelKind).ofRoot ref ref').magnitude := by
  have key (b : ℝ) : Real.logb b (p.magnitude / ref'.magnitude) =
      Real.logb b (p.magnitude / ref.magnitude) - Real.logb b (ref'.magnitude / ref.magnitude) := by
    rw [Real.logb_div hp.ne' h'.ne', Real.logb_div hp.ne' h.ne', Real.logb_div h'.ne' h.ne']
    ring
  have keyLn : Real.log (p.magnitude / ref'.magnitude) =
      Real.log (p.magnitude / ref.magnitude) - Real.log (ref'.magnitude / ref.magnitude) := by
    rw [Real.log_div hp.ne' h'.ne', Real.log_div hp.ne' h.ne', Real.log_div h'.ne' h.ne']
    ring
  rcases chart with r | (_ | _ | _) <;>
    simp only [LevelKind.ofRoot, LogCarrier.logAt, LogCarrier.ln, LogCarrier.log2,
      LogCarrier.log10, LevelChart.base, key, keyLn] <;> ring

/-- With no change of reference the answer still depends on the tolerance, so `zero_only`
needs its hypothesis on the gain: the gain from `c` to itself excludes `x`. -/
example (c x : Quantity k.toKind ℝ) (h : c.magnitude < x.magnitude) :
    ¬ (Within c (k.sub c c) x ↔ Within c (k.sub x c) x) := by
  simp only [Within, LevelKind.mem_about, LevelKind.sub_magnitude]
  intro hiff
  linarith [(hiff.mpr ⟨by linarith, by linarith⟩).2]

/-! ### Power: is a 100 W signal within `g` dB of a 1 W source? Re 1 mW, and re 1 W. -/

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

-- Powers, with magnitudes in milliwatts.
private noncomputable def milliwatt    : Quantity power ℝ := ⟨1⟩
private noncomputable def watt         : Quantity power ℝ := ⟨1000⟩
private noncomputable def hundredWatts : Quantity power ℝ := ⟨100000⟩

example (g : ℝ) :
    Within (dBm.ofRoot milliwatt watt) ⟨g⟩ (dBm.ofRoot milliwatt hundredWatts) ↔
    Within (dBW.ofRoot watt watt) ⟨g⟩ (dBW.ofRoot watt hundredWatts) :=
  about_ref_free (dBm.ofRoot milliwatt watt).magnitude _ _ ⟨g⟩ _ _ ⟨g⟩
    (ofRoot_shift _ _ _ _ (by simp [milliwatt]) (by simp [watt]) (by simp [watt])) rfl
    (ofRoot_shift _ _ _ _ (by simp [milliwatt]) (by simp [watt]) (by simp [hundredWatts]))

/-! ### The wire: is the point at 10 m within `g` of the point at 1 m? Re 1 cm, and re 1 m.
The same two radii as in the rejection probes of Issue164. -/

-- Radial distances, with magnitudes in metres.
private noncomputable def centimetre : Quantity radialDistance ℝ := ⟨1 / 100⟩
private noncomputable def metre      : Quantity radialDistance ℝ := ⟨1⟩
private noncomputable def tenMetres  : Quantity radialDistance ℝ := ⟨10⟩

example (g : ℝ) :
    Within (reCentimetre.ofRoot centimetre metre) ⟨g⟩ (reCentimetre.ofRoot centimetre tenMetres) ↔
    Within (reMetre.ofRoot metre metre) ⟨g⟩ (reMetre.ofRoot metre tenMetres) :=
  about_ref_free (reCentimetre.ofRoot centimetre metre).magnitude _ _ ⟨g⟩ _ _ ⟨g⟩
    (ofRoot_shift _ _ _ _ (by simp [centimetre]) (by simp [metre]) (by simp [metre])) rfl
    (ofRoot_shift _ _ _ _ (by simp [centimetre]) (by simp [metre]) (by simp [tenMetres]))

/-! ### The citation table, checked by Lean -/

open Lean in
run_cmd do
  let env ← getEnv
  for (n, expected) in [(``gain_halfWidth_agrees, true), (``without_citation, false),
      (``zero_only, true)] do
    let some ci := env.find? n | throwError "missing {n}"
    let some v := ci.value? (allowOpaque := true) | throwError "{n} has no proof term here"
    let cites := v.getUsedConstants.contains ``gain_ref_free_of_shift
    unless cites == expected do
      throwError "{n}: cites gain_ref_free_of_shift = {cites}, expected {expected}"
end ForPhysLib.Electromagnetism.Current.InfiniteWire.ReferenceShift
