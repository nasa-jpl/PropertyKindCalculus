/-
# The dimension check of an extent pairing — what it covers and when

`extent_pairing` compares the dimensions that the environment has when it runs. A kind with no
dimension is let through and reported as not checked; a dimension declared later is compared by
`#extent_pairing_dimensions`. The refusal at registration is probed in `Tests/Iso80000/ExtentSeal`.
-/

module

public import PropertyKindCalculus.Dimension
public import PropertyKindCalculus.Extent
meta import PropertyKindCalculus.ExtentDimension

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.ExtentDimension

/-- A probe kind of points. -/
def mark : KindOfProperty := { id := "probe: mark", scale := .interval }
/-- Its extent kind. -/
def gap : KindOfProperty := { id := "probe: gap", scale := .ratio }

-- No dimension yet: accepted, and reported.
/-- A probe pairing. -/
extent_pairing mark_extent : ExtentKind mark gap := cite "this file" "the pairing"

/--
info: dimensions of the extent pairings:
NOT CHECKED PropertyKindCalculus.Paradigm.Clocked.timestamp_extent: no dimension for Paradigm.Clocked.timestamp
NOT CHECKED PropertyKindCalculus.Tests.ExtentDimension.mark_extent: no dimension for mark
-/
#guard_msgs (whitespace := lax) in #extent_pairing_dimensions

/-- The points are lengths. -/
def markDK : DimensionedKind := { kind := mark, dim := Dim.length }

/--
info: dimensions of the extent pairings:
NOT CHECKED PropertyKindCalculus.Paradigm.Clocked.timestamp_extent: no dimension for Paradigm.Clocked.timestamp
NOT CHECKED PropertyKindCalculus.Tests.ExtentDimension.mark_extent: no dimension for gap
-/
#guard_msgs (whitespace := lax) in #extent_pairing_dimensions

/-- The extent is a time, which contradicts the pairing. -/
def gapDK : DimensionedKind := { kind := gap, dim := Dim.time }

/--
error: dimensions of the extent pairings:
DIFFERENT PropertyKindCalculus.Tests.ExtentDimension.mark_extent
NOT CHECKED PropertyKindCalculus.Paradigm.Clocked.timestamp_extent: no dimension for Paradigm.Clocked.timestamp
-/
#guard_msgs (whitespace := lax) in #extent_pairing_dimensions

end PropertyKindCalculus.Tests.ExtentDimension

end Blanket
