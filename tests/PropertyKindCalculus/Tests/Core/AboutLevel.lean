/-
# Validation probes — reference dependence of level intervals (#164)

Adapted from Nicolas Rouquette's `AboutLevel.lean` attachment to #164,
reproducing the defect reported by Heath Sanchez (MathGraph).

The two different verdicts below record the current defect. When a level
half-width is rejected, replace that construction with a rejection probe
and check the gain-based operation against `Within`.
-/

module

public import PropertyKindCalculus
meta import PropertyKindCalculus
import all PropertyKindCalculus.Bounds
import all PropertyKindCalculus.Level
import all PropertyKindCalculus.Quantity

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.AboutLevel

open PropertyKindCalculus

def power : KindOfProperty := { id := "power", scale := .ratio }
def dBm : LevelKind := ⟨power, .power, "1 mW"⟩
def dBW : LevelKind := ⟨power, .power, "1 W"⟩

/-! ## 1. What PKC rejects and accepts -/

-- Rejected: the certified sum of two levels (the link budget example's check).
#check_failure fun (x y : Quantity dBm.toKind Int) => Quantity.add DifferenceKind.ofScale x y

-- The same sum is accepted as the upper endpoint of `about`.
example (c h : Quantity dBm.toKind Int) :
    (IccQ.about c h).hi.q.magnitude = c.magnitude + h.magnitude := by simp

-- The meaningful level and gain combination is rejected.
#check_failure fun (c : Quantity dBm.toKind Int) (g : Quantity dBm.gainKind Int) => IccQ.about c g

/-! ## 2. One physical question, two answers

Powers in milliwatts. PKC's own chart `ofRoot` turns each power into a level. -/

def milliwatt    : Quantity power Float := ⟨1⟩
def watt         : Quantity power Float := ⟨1000⟩
def hundredWatts : Quantity power Float := ⟨100000⟩

-- The source and the test signal, in each presentation.
#guard ((dBm.ofRoot milliwatt watt).magnitude - 30.0).abs < 1e-12
#guard ((dBm.ofRoot milliwatt hundredWatts).magnitude - 50.0).abs < 1e-12
#guard (dBW.ofRoot watt watt).magnitude.abs < 1e-12
#guard ((dBW.ofRoot watt hundredWatts).magnitude - 20.0).abs < 1e-12

/-- "Is the test signal in the interval about the source, with the source's own level as
half-width?" -/
def question (lk : LevelKind) (ref : Quantity lk.root Float)
    (source test : Quantity lk.root Float) : Bool :=
  (IccQ.about (lk.ofRoot ref source) (lk.ofRoot ref source)).memb (lk.ofRoot ref test)

#guard question dBm milliwatt watt hundredWatts == true
#guard question dBW watt watt hundredWatts == false

/-! ## 3. Exactly when a change of reference preserves the interval

Two presentations of the same levels whose readings differ by a common shift `d`. -/

variable {lk₁ lk₂ : LevelKind}

/-- With a level as half-width, the interval read in the second presentation is the first
one shrunk by `d` at each end. -/
theorem about_level_halfWidth (d : Int)
    (c h x : Quantity lk₁.toKind Int) (c' h' x' : Quantity lk₂.toKind Int)
    (hc : c'.magnitude = c.magnitude - d) (hh : h'.magnitude = h.magnitude - d)
    (hx : x'.magnitude = x.magnitude - d) :
    (IccQ.about c' h').Mem x' ↔
      c.magnitude - h.magnitude + d ≤ x.magnitude ∧ x.magnitude ≤ c.magnitude + h.magnitude - d := by
  simp only [IccQ.Mem, LowerBound.le, UpperBound.ge, IccQ.about_lo, IccQ.about_hi]
  omega

/-- For a nonnegative initial half-width, including zero, all membership
answers agree exactly when the shift is zero. -/
theorem about_level_halfWidth_agrees_iff (d : Int)
    (c h : Quantity lk₁.toKind Int) (c' h' : Quantity lk₂.toKind Int)
    (hc : c'.magnitude = c.magnitude - d) (hh : h'.magnitude = h.magnitude - d)
    (hpos : 0 ≤ h.magnitude) :
    (∀ (x : Quantity lk₁.toKind Int) (x' : Quantity lk₂.toKind Int),
        x'.magnitude = x.magnitude - d → ((IccQ.about c h).Mem x ↔ (IccQ.about c' h').Mem x'))
      ↔ d = 0 := by
  constructor
  · intro all
    have lo := all ⟨c.magnitude - h.magnitude⟩ ⟨c.magnitude - h.magnitude - d⟩ rfl
    have hi := all ⟨c.magnitude + h.magnitude⟩ ⟨c.magnitude + h.magnitude - d⟩ rfl
    have out := all ⟨c.magnitude + h.magnitude + 1⟩ ⟨c.magnitude + h.magnitude + 1 - d⟩ rfl
    simp only [IccQ.Mem, LowerBound.le, UpperBound.ge, IccQ.about_lo, IccQ.about_hi] at lo hi out
    omega
  · intro hd x x' hx
    simp only [IccQ.Mem, LowerBound.le, UpperBound.ge, IccQ.about_lo, IccQ.about_hi]
    omega

/-- Membership for a level centre and a gain half-width (issue #164, option 2). -/
def Within (c : Quantity lk₁.toKind Int) (g : Quantity lk₁.gainKind Int)
    (x : Quantity lk₁.toKind Int) : Prop :=
  (IccQ.of (lk₁.shift c ⟨-g.magnitude⟩) (lk₁.shift c g)
    (OrderKind.ofScale lk₁.toKind_allowsOrder)).Mem x

/-- With a gain as half-width (the reference cancels in a gain, so its reading is the same
in both presentations), the interval is the same for every `d`. -/
theorem gain_halfWidth_agrees (d : Int)
    (c x : Quantity lk₁.toKind Int) (g : Quantity lk₁.gainKind Int)
    (c' x' : Quantity lk₂.toKind Int) (g' : Quantity lk₂.gainKind Int)
    (hc : c'.magnitude = c.magnitude - d) (hg : g'.magnitude = g.magnitude)
    (hx : x'.magnitude = x.magnitude - d) :
    Within c g x ↔ Within c' g' x' := by
  change (c.magnitude + -g.magnitude ≤ x.magnitude ∧ x.magnitude ≤ c.magnitude + g.magnitude) ↔
    (c'.magnitude + -g'.magnitude ≤ x'.magnitude ∧ x'.magnitude ≤ c'.magnitude + g'.magnitude)
  omega

/--
info: 'PropertyKindCalculus.Tests.AboutLevel.about_level_halfWidth_agrees_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms about_level_halfWidth_agrees_iff

end PropertyKindCalculus.Tests.AboutLevel

end Blanket
