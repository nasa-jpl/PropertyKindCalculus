/-
# Validation probes — reference dependence of level intervals (#164)

Adapted from Nicolas Rouquette's `AboutLevel.lean` attachment to #164,
reproducing the defect reported by Heath Sanchez (MathGraph).

Keep the old calculation in this test as a negative control. The public API takes a gain.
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
/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `assumption` failed
x y : Quantity dBm.toKind Int
⊢ dBm.toKind.scale.AllowsDifference
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (x y : Quantity dBm.toKind Int) => Quantity.add DifferenceKind.ofScale x y

/--
error: could not synthesize default value for parameter 'ratioScale' using tactics
---
error: the kind of the center is not known to be ratio scale. Below ratio scale the zero is a convention, so a quantity of that kind is a point, not an extent, and cannot be the half-width. Give the half-width at the extent kind (`LevelKind.about`, `ClockedTime.about`, `ExtentKind.about`)
c h : Quantity dBm.toKind Int
⊢ dBm.toKind.IsRational
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (c h : Quantity dBm.toKind Int) => IccQ.about c h
/--
error: Application type mismatch: The argument
  h
has type
  Quantity dBm.toKind Int
but is expected to have type
  Quantity dBm.gainKind Int
in the application
  dBm.about c h
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (c h : Quantity dBm.toKind Int) => dBm.about c h

/-! ## 2. The same question in two presentations

Powers in milliwatts. PKC's own chart `ofRoot` turns each power into a level. -/

def milliwatt    : Quantity power Float := ⟨1⟩
def watt         : Quantity power Float := ⟨1000⟩
def hundredWatts : Quantity power Float := ⟨100000⟩

-- The source and the test signal, in each presentation.
#guard ((dBm.ofRoot milliwatt watt).magnitude - 30.0).abs < 1e-12
#guard ((dBm.ofRoot milliwatt hundredWatts).magnitude - 50.0).abs < 1e-12
#guard (dBW.ofRoot watt watt).magnitude.abs < 1e-12
#guard ((dBW.ofRoot watt hundredWatts).magnitude - 20.0).abs < 1e-12

-- Both former calls with a level half-width must fail.
/--
error: could not synthesize default value for parameter 'ratioScale' using tactics
---
error: the kind of the center is not known to be ratio scale. Below ratio scale the zero is a convention, so a quantity of that kind is a point, not an extent, and cannot be the half-width. Give the half-width at the extent kind (`LevelKind.about`, `ClockedTime.about`, `ExtentKind.about`)
⊢ dBm.toKind.IsRational
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check (IccQ.about (dBm.ofRoot milliwatt watt) (dBm.ofRoot milliwatt watt)).memb
  (dBm.ofRoot milliwatt hundredWatts)
/--
error: could not synthesize default value for parameter 'ratioScale' using tactics
---
error: the kind of the center is not known to be ratio scale. Below ratio scale the zero is a convention, so a quantity of that kind is a point, not an extent, and cannot be the half-width. Give the half-width at the extent kind (`LevelKind.about`, `ClockedTime.about`, `ExtentKind.about`)
⊢ dBW.toKind.IsRational
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check (IccQ.about (dBW.ofRoot watt watt) (dBW.ofRoot watt watt)).memb
  (dBW.ofRoot watt hundredWatts)

-- The same gain now gives the same decision in both presentations.
def inside (k : LevelKind) (ref source test : Quantity k.root Float)
    (g : Quantity k.gainKind Float) : Bool :=
  (k.about (k.ofRoot ref source) g).memb (k.ofRoot ref test)

def narrow : Quantity dBm.gainKind Float := ⟨10⟩
def wide : Quantity dBm.gainKind Float := ⟨25⟩
#guard !(inside dBm milliwatt watt hundredWatts narrow)
#guard !(inside dBW watt watt hundredWatts narrow)
#guard inside dBm milliwatt watt hundredWatts wide
#guard inside dBW watt watt hundredWatts wide

/-! ## 3. Exactly when a change of reference preserves the interval

Two presentations of the same levels whose readings differ by a common shift `d`. -/

variable {lk₁ lk₂ : LevelKind}

/-- Historical membership condition, kept to state the exact boundary of the defect. -/
def oldTest (c h x : Quantity lk₁.toKind Int) : Prop :=
  c.magnitude - h.magnitude ≤ x.magnitude ∧ x.magnitude ≤ c.magnitude + h.magnitude

/-- With a level as half-width, the interval read in the second presentation is the first
one shrunk by `d` at each end. -/
theorem about_level_halfWidth (d : Int)
    (c h x : Quantity lk₁.toKind Int) (c' h' x' : Quantity lk₂.toKind Int)
    (hc : c'.magnitude = c.magnitude - d) (hh : h'.magnitude = h.magnitude - d)
    (hx : x'.magnitude = x.magnitude - d) :
    oldTest c' h' x' ↔
      c.magnitude - h.magnitude + d ≤ x.magnitude ∧ x.magnitude ≤ c.magnitude + h.magnitude - d := by
  unfold oldTest
  omega

/-- For a nonnegative initial half-width, including zero, all membership
answers agree exactly when the shift is zero. -/
theorem about_level_halfWidth_agrees_iff (d : Int)
    (c h : Quantity lk₁.toKind Int) (c' h' : Quantity lk₂.toKind Int)
    (hc : c'.magnitude = c.magnitude - d) (hh : h'.magnitude = h.magnitude - d)
    (hpos : 0 ≤ h.magnitude) :
    (∀ (x : Quantity lk₁.toKind Int) (x' : Quantity lk₂.toKind Int),
        x'.magnitude = x.magnitude - d → (oldTest c h x ↔ oldTest c' h' x'))
      ↔ d = 0 := by
  constructor
  · intro all
    have lo := all ⟨c.magnitude - h.magnitude⟩ ⟨c.magnitude - h.magnitude - d⟩ rfl
    have hi := all ⟨c.magnitude + h.magnitude⟩ ⟨c.magnitude + h.magnitude - d⟩ rfl
    have out := all ⟨c.magnitude + h.magnitude + 1⟩ ⟨c.magnitude + h.magnitude + 1 - d⟩ rfl
    simp only [oldTest] at lo hi out
    omega
  · intro hd x x' hx
    unfold oldTest
    omega

/-- Membership for a level centre and a gain half-width (issue #164, option 2). -/
def Within {R : Type} [Carrier R] [Neg R] [LE R] (c : Quantity lk₁.toKind R)
    (g : Quantity lk₁.gainKind R) (x : Quantity lk₁.toKind R) : Prop :=
  (IccQ.of (lk₁.shift c ⟨-g.magnitude⟩) (lk₁.shift c g)
    (OrderKind.ofScale lk₁.toKind_allowsOrder)).Mem x

-- It is the interval `about` builds, on any carrier whose two additions and two subtractions agree.
example {R : Type} [Carrier R] [Add R] [Sub R] [Neg R] [LE R]
    (add : ∀ a b : R, Carrier.add a b = a + b) (sub_eq : ∀ a b : R, a - b = a + -b)
    (c x : Quantity lk₁.toKind R) (g : Quantity lk₁.gainKind R) :
    (lk₁.about c g).Mem x ↔ Within c g x := by
  rw [LevelKind.about_eq_shift add sub_eq]; rfl

/-- With a gain as half-width (the reference cancels in a gain, so its reading is the same
in both presentations), the interval is the same for every `d`. -/
theorem gain_halfWidth_agrees (d : Int)
    (c x : Quantity lk₁.toKind Int) (g : Quantity lk₁.gainKind Int)
    (c' x' : Quantity lk₂.toKind Int) (g' : Quantity lk₂.gainKind Int)
    (hc : c'.magnitude = c.magnitude - d) (hg : g'.magnitude = g.magnitude)
    (hx : x'.magnitude = x.magnitude - d) :
    (lk₁.about c g).Mem x ↔ (lk₂.about c' g').Mem x' :=
  LevelKind.about_ref_free d c x g c' x' g' (by omega) hg (by omega)

-- A negative gain excludes every level, the center included.
example (c x : Quantity lk₁.toKind Int) (g : Quantity lk₁.gainKind Int) (hg : g.magnitude < 0) :
    ¬ (lk₁.about c g).Mem x := LevelKind.not_mem_about_of_neg c x g hg

/--
info: 'PropertyKindCalculus.Tests.AboutLevel.about_level_halfWidth_agrees_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms about_level_halfWidth_agrees_iff

end PropertyKindCalculus.Tests.AboutLevel

end Blanket
