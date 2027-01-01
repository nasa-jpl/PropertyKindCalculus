/-
# `extent_pairing` — what the registration accepts and what it refuses

A pairing of a point kind with its extent kind is stated on the authority of a source. Two pairings
are registered here, for probe kinds; the rest are refusals, one for each check.
The seal of `ExtentKind` itself and the dimension check are probed in `Tests/Iso80000`, where a kind
of another dimension is at hand.
-/

module

public import PropertyKindCalculus
public import PropertyKindCalculus.Paradigm.PlatformKinds
meta import PropertyKindCalculus.ExtentRegistry

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.ExtentRegistry

open PropertyKindCalculus PropertyKindCalculus.Paradigm.Clocked PropertyKindCalculus.Paradigm.Platform

/-- A probe kind of points: a position along a marked road. -/
def roadMark : KindOfProperty := { id := "probe: road mark", scale := .interval }
/-- The kind of what separates two road marks. -/
def roadDistance : KindOfProperty := { id := "probe: road distance", scale := .ratio }
/-- A nominal kind: names, with nothing between them. -/
def roadName : KindOfProperty := { id := "probe: road name", scale := .nominal }

/-! ## 1. Accepted: a first pairing with a source -/

/-- A probe pairing. -/
extent_pairing roadMark_extent : ExtentKind roadMark roadDistance := cite "this file" "section 1"

#check (roadMark_extent : ExtentKind roadMark roadDistance)
#guard_msgs (error) in
#check fun (m : Quantity roadMark Int) (d : Quantity roadDistance Int) => roadMark_extent.about m d
/--
info: 'PropertyKindCalculus.Tests.ExtentRegistry.roadMark_extent' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in #print axioms roadMark_extent

/-! ## 2. Refused: no source -/

/--
error: `extent_pairing` needs a source, the document and the clause or item in it that says what separates two points of this kind
-/
#guard_msgs (whitespace := lax) in
extent_pairing noDocument : ExtentKind roadMark roadDistance := cite " " "section 1"

/--
error: `extent_pairing` needs a source, the document and the clause or item in it that says what separates two points of this kind
-/
#guard_msgs (whitespace := lax) in
extent_pairing noItem : ExtentKind roadMark roadDistance := cite "this file" ""

/-! ## 3. Refused: a second extent kind for one point kind -/

/--
error: the point kind
  timestamp
already has an extent kind: 'PropertyKindCalculus.Paradigm.Clocked.timestamp_extent' pairs it with
  duration
citing ISO 80000-3, 3-9. A point kind has one extent kind
-/
#guard_msgs (whitespace := lax) in
extent_pairing timestamp_second : ExtentKind timestamp elapsedTime := cite "this file" "section 3"

/-- Another name for the kind `timestamp`. -/
def readingOfAClock : KindOfProperty := timestamp

-- Another name for the same kind is the same kind.
/--
error: the point kind
  readingOfAClock
already has an extent kind: 'PropertyKindCalculus.Paradigm.Clocked.timestamp_extent' pairs it with
  duration
citing ISO 80000-3, 3-9. A point kind has one extent kind
-/
#guard_msgs (whitespace := lax) in
extent_pairing renamed_second : ExtentKind readingOfAClock elapsedTime := cite "this file" "section 3"

-- A ratio-scale kind has itself.
/--
error: the point kind
  roadDistance
is ratio scale, so it is its own extent kind (`ExtentKind.ofRatio`) and takes no other
-/
#guard_msgs (whitespace := lax) in
extent_pairing ratio_second : ExtentKind roadDistance duration := cite "this file" "section 3"

/-- A level kind. -/
def dBmProbe : LevelKind := { root := roadDistance, chart := .power, ref := "probe reference" }
/-- The kind of a level, under a name that does not say so. -/
def hiddenLevel : KindOfProperty := dBmProbe.toKind

-- A level kind has its gain kind.
/--
error: the point kind
  hiddenLevel
is a level kind, so its extent kind is its gain kind (`LevelKind.gainKind_extent`) and it takes no other
-/
#guard_msgs (whitespace := lax) in
extent_pairing level_second : ExtentKind hiddenLevel roadDistance := cite "this file" "section 3"

/-- The same kind, rebuilt from its fields. -/
def rebuiltLevel : KindOfProperty :=
  { id := dBmProbe.toKind.id, scale := .ordinal, examPrinciple := dBmProbe.toKind.examPrinciple }
example : rebuiltLevel = dBmProbe.toKind := rfl

/--
error: the point kind
  rebuiltLevel
is a level kind, so its extent kind is its gain kind (`LevelKind.gainKind_extent`) and it takes no other
-/
#guard_msgs (whitespace := lax) in
extent_pairing level_third : ExtentKind rebuiltLevel roadDistance := cite "this file" "section 3"

/-- An ordinal probe kind that is not the kind of a level. -/
def roadGrade : KindOfProperty := { id := "probe: road grade", scale := .ordinal }

-- Accepted: the points have to be ordered, and no more.
/-- A probe pairing. -/
extent_pairing roadGrade_extent : ExtentKind roadGrade roadDistance := cite "this file" "section 3"

/-! ## 4. Refused: the scales -/

/--
error: the point kind
  roadName
is nominal: nothing lies between two of its properties, so nothing separates them
-/
#guard_msgs (whitespace := lax) in
extent_pairing nominalPoint : ExtentKind roadName roadDistance := cite "this file" "section 4"

/-- Another interval-scale probe kind, not paired with anything. -/
def riverMark : KindOfProperty := { id := "probe: river mark", scale := .interval }

/--
error: the extent kind
  roadMark
is not ratio scale: what separates two points has a true zero, "no separation", which no convention moves
-/
#guard_msgs (whitespace := lax) in
extent_pairing intervalExtent : ExtentKind riverMark roadMark := cite "this file" "section 4"

/-! ## 5. Refused: not one pairing of two kinds -/

/-- error: expected a pairing `ExtentKind point extent` -/
#guard_msgs (whitespace := lax) in
extent_pairing notAPairing : DifferenceKind riverMark := cite "this file" "section 5"

/-- error: expected a pairing `ExtentKind point extent` -/
#guard_msgs (whitespace := lax) in
extent_pairing everyKind : ∀ k : KindOfProperty, ExtentKind k roadDistance := cite "this file" "section 5"

-- A refused registration declares nothing and records nothing.
/-- error: Unknown identifier `timestamp_second` -/
#guard_msgs (whitespace := lax) in #check timestamp_second

/--
info: 4 extent pairing(s) on authority:
PropertyKindCalculus.Paradigm.Clocked.timestamp_extent: timestamp → duration [ISO 80000-3, 3-9]
PropertyKindCalculus.Paradigm.Platform.monotonicTimestamp_extent: monotonicTimestamp → elapsedTime [ISO 80000-3, 3-9]
PropertyKindCalculus.Tests.ExtentRegistry.roadGrade_extent: roadGrade → roadDistance [this file, section 3]
PropertyKindCalculus.Tests.ExtentRegistry.roadMark_extent: roadMark → roadDistance [this file, section 1]
-/
#guard_msgs (whitespace := lax) in #extent_pairings

end PropertyKindCalculus.Tests.ExtentRegistry

end Blanket
