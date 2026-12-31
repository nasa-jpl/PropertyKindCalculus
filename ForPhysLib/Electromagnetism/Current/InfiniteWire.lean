/-
# The infinite wire — a level that upstream types as a plain potential

**Source.** `Physlib/Electromagnetism/Current/InfiniteWire.lean`. Upstream defines the
potential of an infinite wire carrying a current `I` through the transverse profile
`r ↦ (-I·μ₀ / 2π) · log ‖r‖`. The logarithm is taken of a bare distance; no reference
length appears.

That makes the potential a *level* of the radial distance, with the coordinate's length
unit as its reference, and it puts upstream in the situation of issue #164
(`IccQ.about` at a level kind). Four experiments, one file each.

* **`UnitDependence`: upstream.** A change of length unit shifts the potential by a
  constant; differences are unaffected; a comparison of the value with a fixed bound gives
  two answers for one point (`threshold_depends_on_unit`), and no type forbids writing it.
* **`RadialDistanceLevel`: kinded.** The same reading is a `LevelKind` on radial distance
  (item 3-1.9) with the natural-logarithm chart, one kind per reference
  (`wireProfile_eq_level`). The certified sum and the energetic sum of two such levels are
  refused; their difference is a gain and is independent of the reference
  (`gain_ref_free`).
* **`Issue164`: the defect, reproduced.** `IccQ.about` still accepts two of these levels,
  and its answer depends on the reference (`about_depends_on_ref`). The level-with-gain
  interval that would be meaningful is refused.
* **`ReferenceShift`: the requirement for a repair.** Membership with a gain half-width
  is independent of the reference. The experiment varies the proof's citation and the
  scope of the claim separately, checking both in Lean.
-/

module

public import ForPhysLib.Electromagnetism.Current.InfiniteWire.UnitDependence
public import ForPhysLib.Electromagnetism.Current.InfiniteWire.RadialDistanceLevel
public import ForPhysLib.Electromagnetism.Current.InfiniteWire.Issue164
public import ForPhysLib.Electromagnetism.Current.InfiniteWire.ReferenceShift

@[expose] public section
