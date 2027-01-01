module

public import PropertyKindCalculus.Kind
public import PropertyKindCalculus.Bounds
public import PropertyKindCalculus.Extent
public import PropertyKindCalculus.Quantity
public import PropertyKindCalculus.Frame
meta import PropertyKindCalculus.ExtentRegistry

/-!
# Clocked time — a time referenced to a clock

A *time* read off a clock is a point on that clock's axis: an **interval-scale** quantity
(`timestamp`), whose zero is the clock's own arbitrary origin, so two readings subtract into a
**duration** (ratio scale) and nothing else combines them — in particular two readings do not
*add* (the sum moves with the origin), and a reading of one clock is not a reading of another
(the origins differ). The clock is a `Frame`: the identified reference the readings are relative
to, as a coordinate frame is for components.

`ClockedTime clock R` is deliberately **its own structure**, indexed by the clock, and *not* an
`InFrame` alias: `InFrame`'s generic `add` (licensed by a `DifferenceKind`) and `toFrameScalar`
(scalars are frame-invariant, readings are not) are exactly the operations a clock reading must
not have. The licensed operations are `sub` (reading − reading = duration), `shift` (reading +
duration = reading), `about` (reading ± duration, an interval on the same clock), and `convert`
across clocks under an explicit `ClockOffset`.

`DifferenceKind timestamp` does hold (`timestamp_difference`): the scale is interval, and two
readings may be subtracted. It is therefore not what keeps two readings from being added. That
is done by `ClockedTime`, which has no such operation, and by `timestamp_extent`: what is laid
off from a reading is a duration, and a reading is not one (`timestamp_not_self_extent`). On a
bare `Quantity timestamp R`, `Quantity.add` with the difference witness still type-checks.
Issue #172 tracks that.

This is the kind of property a time model (MARS's `Time` instance of a network, SysML's
`@TimeModel`) is an instance of, at any carrier `R` — `Nat` ticks, `Rat`, `Real` seconds. -/

public section Interface

namespace PropertyKindCalculus.Paradigm.Clocked

open PropertyKindCalculus

/-- A reading of a clock — interval scale: differences mean something, ratios do not. -/
@[expose] def timestamp : KindOfProperty := { id := "clock timestamp", scale := .interval }

/-- The span between two readings of one clock — ratio scale (a true zero, "twice as long"). -/
@[expose] def duration : KindOfProperty := { id := "duration", scale := .ratio }

theorem timestamp_ne_duration : timestamp ≠ duration := by decide

/-- Durations add and subtract, into durations. -/
theorem duration_difference : DifferenceKind duration := DifferenceKind.ofScale

/-- Two readings may be subtracted (interval scale). The witness does not say that the result is
a reading: it is a duration (`ClockedTime.sub`). A reading is a point on an affine axis, and the
sum of two readings has no meaning although this witness alone does not refuse it (issue #172). -/
theorem timestamp_difference : DifferenceKind timestamp := DifferenceKind.ofScale

/-- **What separates two readings is a duration.** The source is the catalogue entry of `duration`. -/
extent_pairing timestamp_extent : ExtentKind timestamp duration := cite "ISO 80000-3" "3-9"

/-- **A reading is not the extent of a reading**, so it is never the half-width of an interval
about one. -/
theorem timestamp_not_self_extent : ¬ ExtentKind timestamp timestamp := fun h =>
  nomatch ExtentKind.self_iff.mp h

/-- A duration, at carrier `R`. -/
abbrev Duration (R : Type) := Quantity duration R

/-- **A time referenced to a clock**: a `timestamp` reading on `clock`'s axis. The clock is a
phantom index — the only way to relate readings of two clocks is `ClockedTime.convert` under an
explicit `ClockOffset`. -/
structure ClockedTime (clock : Frame) (R : Type) where
  /-- The reading as a `timestamp` quantity. -/
  q : Quantity timestamp R

/-- **The offset between two clocks**: `b`'s reading minus `a`'s at the same instant (a
duration), the evidence `convert` needs to re-reference a reading. -/
structure ClockOffset (a b : Frame) (R : Type) where
  /-- `b − a`, at any one instant. -/
  d : Duration R

namespace ClockedTime

variable {clock a b : Frame} {R : Type}

/-- A reading from its value on the clock's axis. -/
@[expose] def ofValue (r : R) : ClockedTime clock R := ⟨⟨r⟩⟩

/-- The value on the clock's axis. -/
@[expose] def value (t : ClockedTime clock R) : R := t.q.magnitude

@[simp] theorem value_ofValue (r : R) : (ofValue (clock := clock) r).value = r := rfl

/-- The duration from `u` to `t` — two readings of the *same* clock, by the frame index. -/
@[expose] def sub [Sub R] (t u : ClockedTime clock R) : Duration R := ⟨t.value - u.value⟩

/-- The reading `d` after `t`, on the same clock. -/
@[expose] def shift [Add R] (t : ClockedTime clock R) (d : Duration R) : ClockedTime clock R :=
  ⟨⟨t.value + d.magnitude⟩⟩

@[simp] theorem value_shift [Add R] (t : ClockedTime clock R) (d : Duration R) :
    (t.shift d).value = t.value + d.magnitude := rfl

@[simp] theorem magnitude_sub [Sub R] (t u : ClockedTime clock R) :
    (t.sub u).magnitude = t.value - u.value := rfl

@[ext] theorem ext {t u : ClockedTime clock R} (h : t.value = u.value) : t = u := by
  cases t with | mk q => cases q; cases u with | mk q' => cases q'; cases h; rfl

/-- Re-reference a reading of clock `a` to clock `b` under the offset `b − a`. The *only*
cross-clock operation; there is no relabelling. -/
@[expose] def convert [Add R] (o : ClockOffset a b R) (t : ClockedTime a R) : ClockedTime b R :=
  ⟨⟨t.value + o.d.magnitude⟩⟩

@[simp] theorem value_convert [Add R] (o : ClockOffset a b R) (t : ClockedTime a R) :
    (convert o t).value = t.value + o.d.magnitude := rfl

/-- Converting both readings leaves their duration unchanged (`Int` carrier). -/
theorem sub_convert_int (o : ClockOffset a b Int) (t u : ClockedTime a Int) :
    (convert o t).sub (convert o u) = t.sub u := by
  apply Quantity.ext; simp; omega

/-- Shifting by a duration and reading the duration back are inverse (`Int` carrier; the core
stays Mathlib-free, so the law is stated per carrier). -/
theorem sub_shift_int (t : ClockedTime clock Int) (d : Duration Int) : (t.shift d).sub t = d := by
  apply Quantity.ext; simp; omega

/-- The reading `t.sub u` after `u` is `t` (`Int` carrier). -/
theorem shift_sub_int (t u : ClockedTime clock Int) : u.shift (t.sub u) = t := by
  apply ext; simp; omega

/-- `sub_shift` in ticks (`Nat`, no negatives). -/
theorem sub_shift_nat (t : ClockedTime clock Nat) (d : Duration Nat) : (t.shift d).sub t = d := by
  apply Quantity.ext; simp

/-- `shift_sub` in ticks: needs `u` no later than `t` (truncated subtraction). -/
theorem shift_sub_nat (t u : ClockedTime clock Nat) (h : u.value ≤ t.value) :
    u.shift (t.sub u) = t := by
  apply ext; simp; omega

end ClockedTime

/-- **An interval of readings of one clock.** Indexed by the clock as `ClockedTime` is, so that
a reading of another clock cannot be tested against it without a `convert`. -/
structure ClockedInterval (clock : Frame) (R : Type) where
  /-- The interval on the clock's axis. -/
  q : IccQ timestamp R

/-- Membership of a reading of the *same* clock: `IccQ.Mem` on the clock's axis. -/
@[expose] def ClockedInterval.Mem {clock : Frame} {R : Type} [LE R]
    (I : ClockedInterval clock R) (t : ClockedTime clock R) : Prop := I.q.Mem t.q

namespace ClockedTime

variable {clock a b : Frame} {R : Type}

/-- **The interval `center ± halfWidth` about a reading**, with a duration as half-width:
`ExtentKind.about` at `timestamp_extent`, on the clock of the center. A negative duration gives
the empty interval (`not_mem_about_of_neg`). -/
@[expose] def about [Add R] [Sub R] (center : ClockedTime clock R) (halfWidth : Duration R) :
    ClockedInterval clock R :=
  ⟨timestamp_extent.about center.q halfWidth⟩

/-- Membership, read on the carrier. No law of the carrier is assumed. -/
theorem mem_about [Add R] [Sub R] [LE R] (c t : ClockedTime clock R) (w : Duration R) :
    (c.about w).Mem t ↔
      c.value - w.magnitude ≤ t.value ∧ t.value ≤ c.value + w.magnitude :=
  timestamp_extent.mem_about c.q t.q w

/-- The upper endpoint is the center shifted by the half-width. -/
theorem about_hi_eq_shift [Add R] [Sub R] (c : ClockedTime clock R) (w : Duration R) :
    (c.about w).q.hi.q = (c.shift w).q := by
  apply Quantity.ext; rw [about, ExtentKind.about_hi]; rfl

/-- **The interval about a reading does not depend on the epoch.** Converting the center and the
tested reading to a clock with another epoch, and keeping the duration, changes no membership
decision.

For every `LawfulExtentCarrier`, `Int` and `Nat` ticks among them (`ℝ` through
`PropertyKindCalculus.BoundsReal`). Nothing is assumed about the sign of the duration or of
the offset. -/
theorem about_epoch_free [Add R] [Sub R] [LE R] [LawfulExtentCarrier R] (o : ClockOffset a b R)
    (c t : ClockedTime a R) (w : Duration R) :
    ((convert o c).about w).Mem (convert o t) ↔ (c.about w).Mem t :=
  ExtentKind.mem_about_add timestamp_extent timestamp_extent o.d.magnitude rfl rfl rfl

/-- **A negative duration gives the empty interval**, on the carriers of
`ExtentKind.not_mem_about_of_neg`. -/
theorem not_mem_about_of_neg [Zero R] [Add R] [Sub R] [LE R] [LT R] [LawfulExtentCarrier R]
    [Std.IsPreorder R] [Std.LawfulOrderLT R] [Std.LawfulLeftIdentity (· + · : R → R → R) 0]
    (c t : ClockedTime clock R) (w : Duration R) (hw : w.magnitude < 0) :
    ¬ (c.about w).Mem t :=
  timestamp_extent.not_mem_about_of_neg c.q t.q hw

end ClockedTime

/-- Clock readings in ticks (MARS's `Time Nat`). -/
abbrev TickTime (clock : Frame) := ClockedTime clock Nat

/-- Clock readings on a dense clock (MARS's `Time Rat`). -/
abbrev RatTime (clock : Frame) := ClockedTime clock Rat

end PropertyKindCalculus.Paradigm.Clocked
