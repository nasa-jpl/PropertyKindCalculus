/-
# The clock kinds, anchored in the ISO 80000 catalogue

`PropertyKindCalculus.Paradigm.ClockedTime` is in the core, which has no dimensions. This annex
gives its two kinds their dimension, so that the pairing `timestamp_extent` (a reading with a
duration) is checked by `#extent_pairing_dimensions` and not only cited.
-/

module

public import PropertyKindCalculus.Paradigm.ClockedTime
public import PropertyKindCalculus.Iso80000.Part3

@[expose] public section Blanket

namespace PropertyKindCalculus.Iso80000.ClockedTime

open PropertyKindCalculus.Paradigm

/-- The duration of the clock layer is the catalogued kind *duration* (3-9), which is the item
`timestamp_extent` cites. -/
theorem duration_is_3_9 :
    Clocked.duration = Part3.duration.kind ∧ Part3.durationCK.item = "3-9" := ⟨rfl, rfl⟩

/-- A reading of a clock, dimension `T`. A reading is not a duration, so it has no catalogue item. -/
def timestampDK : DimensionedKind := { kind := Clocked.timestamp, dim := Dim.time }

/-- Two kinds of one dimension and different scales. -/
theorem timestamp_dim_eq_duration_dim :
    timestampDK.toDimension = Part3.duration.toDimension ∧
      timestampDK.kind ≠ Part3.duration.kind := ⟨rfl, by decide⟩

end PropertyKindCalculus.Iso80000.ClockedTime

end Blanket
