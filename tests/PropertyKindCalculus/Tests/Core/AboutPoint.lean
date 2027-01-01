/-
# Validation probes — the half-width of an interval about a point is an extent (#164)

`AboutLevel` covers the kinds built with `LevelKind`. Here the points are clock readings, an
interval-scale kind: two readings may be subtracted, and still neither can be a half-width.

Two clocks read the same instants. Clock B starts later than clock A. The numbers entered are
durations, in seconds. Every reading is built from one of them: a reading is the clock's own
epoch shifted by the time elapsed since it.
-/

module

public import PropertyKindCalculus
public import PropertyKindCalculus.Paradigm.PlatformKinds
meta import PropertyKindCalculus
meta import PropertyKindCalculus.Paradigm.PlatformKinds
import all PropertyKindCalculus.Extent
import all PropertyKindCalculus.Bounds
import all PropertyKindCalculus.Quantity
import all PropertyKindCalculus.QuantityFunction
import all PropertyKindCalculus.Agreement

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.AboutPoint

open PropertyKindCalculus PropertyKindCalculus.Paradigm PropertyKindCalculus.Paradigm.Clocked

/-! ## 1. What is refused -/

-- A reading as the half-width about a reading.
/--
error: could not synthesize default value for parameter 'ratioScale' using tactics
---
error: the kind of the center is not known to be ratio scale. Below ratio scale the zero is a convention, so a quantity of that kind is a point, not an extent, and cannot be the half-width. Give the half-width at the extent kind (`LevelKind.about`, `ClockedTime.about`, `ExtentKind.about`)
t : Quantity timestamp Int
⊢ timestamp.IsRational
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (t : Quantity timestamp Int) => IccQ.about t t

-- The same for the process's monotonic clock.
/--
error: could not synthesize default value for parameter 'ratioScale' using tactics
---
error: the kind of the center is not known to be ratio scale. Below ratio scale the zero is a convention, so a quantity of that kind is a point, not an extent, and cannot be the half-width. Give the half-width at the extent kind (`LevelKind.about`, `ClockedTime.about`, `ExtentKind.about`)
t : Quantity Platform.monotonicTimestamp Int
⊢ Platform.monotonicTimestamp.IsRational
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (t : Quantity Platform.monotonicTimestamp Int) => IccQ.about t t

-- The constructor about a reading asks for a duration.
/--
error: Application type mismatch: The last
  t
argument has type
  Quantity timestamp Int
but is expected to have type
  Quantity duration Int
in the application
  timestamp_extent.about t t
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (t : Quantity timestamp Int) => timestamp_extent.about t t

/--
error: Application type mismatch: The last
  t
argument has type
  ClockedTime clock Int
but is expected to have type
  Duration Int
in the application
  t.about t
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (clock : Frame) (t : ClockedTime clock Int) => t.about t

-- The cause: a difference witness holds at the kind, an extent witness with itself does not.
example : DifferenceKind timestamp := timestamp_difference
example : ¬ ExtentKind timestamp timestamp := timestamp_not_self_extent
example (k : LevelKind) : ¬ ExtentKind k.toKind k.toKind := fun h =>
  nomatch ExtentKind.self_iff.mp h

/-! ## 2. The same instants on two clocks -/

def clockA : Frame := ⟨"clock A"⟩
def clockB : Frame := ⟨"clock B"⟩

/-- A clock's reading at its own epoch. -/
def epoch (clock : Frame) : ClockedTime clock Int := ⟨Quantity.zero⟩

-- Durations, in seconds: the only numbers entered.
def centerElapsed : Duration Int := ⟨1000⟩
def testElapsed : Duration Int := ⟨1020⟩
def otherElapsed : Duration Int := ⟨50⟩
def epochLag : Duration Int := ⟨100⟩
def narrow : Duration Int := ⟨10⟩
def wide : Duration Int := ⟨25⟩

/-- Clock B's epoch is `epochLag` after clock A's, so its readings are smaller by that much. -/
def offsetAB : ClockOffset clockA clockB Int := ⟨-epochLag⟩

def center : ClockedTime clockA Int := (epoch clockA).shift centerElapsed
def test : ClockedTime clockA Int := (epoch clockA).shift testElapsed
def other : ClockedTime clockA Int := (epoch clockA).shift otherElapsed

-- A duration as half-width: accepted, and both clocks give the same answer.
example : (center.about wide).Mem test := by rw [ClockedTime.mem_about]; decide
example : ¬ (center.about narrow).Mem test := by rw [ClockedTime.mem_about]; decide
example : ((center.convert offsetAB).about wide).Mem (test.convert offsetAB) := by
  rw [ClockedTime.mem_about]; decide
example : ¬ ((center.convert offsetAB).about narrow).Mem (test.convert offsetAB) := by
  rw [ClockedTime.mem_about]; decide

-- A reading of clock B cannot be tested against an interval on clock A.
/--
error: Application type mismatch: The argument
  testOnB
has type
  ClockedTime clockB Int
but is expected to have type
  ClockedTime clockA Int
in the application
  (center.about wide).Mem testOnB
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (testOnB : ClockedTime clockB Int) => (center.about wide).Mem testOnB

/-! ### Negative control: the interval `about` used to build

`formerAbout` adds and subtracts two readings with the operators, which are gated by the kind
and not by its scale. -/

def formerAbout (c h : Quantity timestamp Int) : IccQ timestamp Int := IccQ.of (c - h) (c + h)

theorem mem_formerAbout (c h t : Quantity timestamp Int) :
    (formerAbout c h).Mem t ↔
      c.magnitude - h.magnitude ≤ t.magnitude ∧ t.magnitude ≤ c.magnitude + h.magnitude := Iff.rfl

-- With a reading as half-width the two clocks disagree: on clock A the test is inside …
example : (formerAbout center.q other.q).Mem test.q := by
  rw [mem_formerAbout]; decide

-- … and on clock B the same instants give the opposite answer.
example : ¬ (formerAbout (center.convert offsetAB).q (other.convert offsetAB).q).Mem
    (test.convert offsetAB).q := by
  rw [mem_formerAbout]; decide

/-- The two answers differ for *every* later epoch and every non-negative reading used as
half-width, at the instant on the upper endpoint. -/
theorem formerAbout_depends_on_epoch {a b : Frame} (o : ClockOffset a b Int)
    (later : o.d.magnitude < 0) (c h t : ClockedTime a Int) (hpos : 0 ≤ h.value)
    (onUpper : t.value = c.value + h.value) :
    (formerAbout c.q h.q).Mem t.q ∧
      ¬ (formerAbout (c.convert o).q (h.convert o).q).Mem (t.convert o).q := by
  rw [mem_formerAbout, mem_formerAbout]
  simp only [ClockedTime.convert, ClockedTime.value] at *
  omega

/-! ## 3. Independence from the epoch, and what a negative duration means -/

-- On integer readings and on natural-number ticks, by one theorem.
example {a b : Frame} (o : ClockOffset a b Int) (c t : ClockedTime a Int) (w : Duration Int) :
    ((c.convert o).about w).Mem (t.convert o) ↔ (c.about w).Mem t :=
  ClockedTime.about_epoch_free o c t w
example {a b : Frame} (o : ClockOffset a b Nat) (c t : TickTime a) (w : Duration Nat) :
    ((c.convert o).about w).Mem (t.convert o) ↔ (c.about w).Mem t :=
  ClockedTime.about_epoch_free o c t w

-- A negative duration excludes every reading, the center included.
example (t : ClockedTime clockA Int) : ¬ (center.about (-wide)).Mem t :=
  center.not_mem_about_of_neg t (-wide) (by decide)

-- `Float` does not satisfy the carrier laws, and no instance says it does.
/--
error: failed to synthesize
  LawfulExtentCarrier Float

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs (error, whitespace := lax) in
#synth LawfulExtentCarrier Float

/-! ## 4. Other kinds -/

-- The monotonic clock is paired with the elapsed time.
#check fun (t : Quantity Platform.monotonicTimestamp Int)
  (w : Quantity Platform.elapsedTime Int) => Platform.monotonicTimestamp_extent.about t w

-- At ratio scale the kind is its own extent kind, and the same-kind constructor is unchanged.
example : (IccQ.about centerElapsed wide).Mem testElapsed := by
  rw [IccQ.mem_about]; decide
example : ¬ (IccQ.about centerElapsed narrow).Mem testElapsed := by
  rw [IccQ.mem_about]; decide

/-- The agreement interval is still `reference ± max (rel·|reference|) floor`. -/
example {k : KindOfProperty} (hk : k.IsRational) (reference floor : Quantity k Float)
    (rel : Quantity relativeTolerance Float) :
    let scaled := Quantity.mul (toleranceLaw k hk) rel ⟨reference.magnitude.abs⟩
    let halfWidth := if scaled.magnitude ≥ floor.magnitude then scaled else floor
    agreementInterval reference rel floor hk =
      IccQ.of (reference - halfWidth) (reference + halfWidth)
        (OrderKind.ofScale (by rw [(hk : k.scale = .ratio)]; trivial)) := rfl

/-- info: 'PropertyKindCalculus.ExtentKind.mem_about_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms ExtentKind.mem_about_add
/-- info: 'PropertyKindCalculus.ExtentKind.not_mem_about_of_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms ExtentKind.not_mem_about_of_neg

end PropertyKindCalculus.Tests.AboutPoint

end Blanket
