/-
# `ExtentKind timestamp mass` cannot be built (#164)

A clock reading is ordered and a mass is ratio scale, so the scales alone accept a mass as what
separates two readings. None of the ways a user has to build a proof makes that pairing: the
constructor is sealed, and the registration compares the two dimensions.

This file does not use `import all`, so it sees what a user of the library sees.
-/

module

public import PropertyKindCalculus.Iso80000.ClockedTime
public import PropertyKindCalculus.Iso80000.PlatformSizing
public import PropertyKindCalculus.Iso80000.Part4
public import PropertyKindCalculus.Iso80000.Part5
public import PropertyKindCalculus.Iso80000.Part6
public import PropertyKindCalculus.Bounds
meta import PropertyKindCalculus.ExtentDimension

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.Iso80000.ExtentSeal

open PropertyKindCalculus PropertyKindCalculus.Iso80000 PropertyKindCalculus.Paradigm.Clocked

-- The scales accept the pair: what refuses it below is not a scale.
example : timestamp.scale.AllowsOrder := trivial
example : Part4.mass.kind.IsRational := rfl

/-! ## 1. Every way to write the proof is refused -/

-- The anonymous constructor.
/--
error: Invalid `⟨...⟩` notation: Constructor for `PropertyKindCalculus.ExtentKind` is marked as private
-/
#guard_msgs (whitespace := lax) in
example : ExtentKind timestamp Part4.mass.kind := ⟨trivial, rfl, trivial⟩

-- The structure notation.
/-- error: invalid {...} notation, constructor for `ExtentKind` is marked as private -/
#guard_msgs (whitespace := lax) in
example : ExtentKind timestamp Part4.mass.kind :=
  { pointOrdered := trivial, extentRational := rfl, authorized := trivial }

-- The structure notation, from a pairing that exists.
/-- error: invalid {...} notation, constructor for `ExtentKind` is marked as private -/
#guard_msgs (whitespace := lax) in
example : ExtentKind timestamp Part4.mass.kind :=
  { timestamp_extent with extentRational := rfl }

-- The constructor by name.
/-- error: Unknown constant `PropertyKindCalculus.ExtentKind.mk` -/
#guard_msgs (whitespace := lax) in
example : ExtentKind timestamp Part4.mass.kind := ExtentKind.mk trivial rfl trivial

-- The constructor that read the scales off the two kinds: removed.
/-- error: Unknown constant `PropertyKindCalculus.ExtentKind.ofScale` -/
#guard_msgs (whitespace := lax) in
example : ExtentKind timestamp Part4.mass.kind := ExtentKind.ofScale

-- The tactic `constructor` applies a private constructor. It leaves the seal to prove.
/--
error: unsolved goals
case authorized
⊢ ExtentKind.Authorized timestamp (Part4.mass.kind LTMCTDimensionBase)
-/
#guard_msgs (whitespace := lax) in
example : ExtentKind timestamp Part4.mass.kind := by
  constructor
  · trivial
  · exact rfl

-- No tactic proves the seal, and the search finds no lemma that does.
/-- error: `exact?` could not close the goal. Try `apply?` to see partial suggestions. -/
#guard_msgs (whitespace := lax) in
example : ExtentKind timestamp Part4.mass.kind := by
  constructor
  · trivial
  · exact rfl
  · first | trivial | constructor | decide | (unfold ExtentKind.Authorized; trivial) | exact?

-- The checked way needs one kind twice.
/--
error: Type mismatch
  ExtentKind.ofRatio (KindOfProperty.IsRational.ofScale ?m.6)
has type
  ExtentKind (Part4.mass.kind LTMCTDimensionBase) (Part4.mass.kind LTMCTDimensionBase)
but is expected to have type
  ExtentKind timestamp (Part4.mass.kind LTMCTDimensionBase)
-/
#guard_msgs (whitespace := lax) in
example : ExtentKind timestamp Part4.mass.kind :=
  ExtentKind.ofRatio (k := Part4.mass.kind) KindOfProperty.IsRational.ofScale

/-! ## 2. A citation does not help where the dimensions differ -/

-- `timestamp` has its extent kind, so the registration refuses a second one before it compares
-- dimensions. The dimension check is shown at a catalogue entry that is not paired.
/--
error: the point kind
  timestamp
already has an extent kind: 'PropertyKindCalculus.Paradigm.Clocked.timestamp_extent' pairs it with
  duration
citing ISO 80000-3, 3-9. A point kind has one extent kind
-/
#guard_msgs (whitespace := lax) in
extent_pairing timestamp_mass : ExtentKind timestamp Part4.mass.kind := cite "this file" "section 2"

/--
error: the point kind
  Part5.celsiusTemperature.kind LTMCTDimensionBase
and the extent kind
  Part4.mass.kind LTMCTDimensionBase
have different dimensions: what separates two points has the dimension of the points
-/
#guard_msgs (whitespace := lax) in
extent_pairing celsius_mass : ExtentKind Part5.celsiusTemperature.kind Part4.mass.kind :=
  cite "this file" "section 2"

/-! ## 3. Accepted: a voltage about an electric potential -/

#guard_msgs (error) in
#check fun (v : Quantity Part6.electricPotential.kind Int)
    (d : Quantity Part6.electricPotentialDifference.kind Int) =>
  Part6.electricPotential_extent.about v d

-- The item cited is the catalogue entry of the extent kind.
example : Part6.electricPotentialDifferenceCK.item = "6-11.2" := rfl
example : Part6.electricPotentialDifferenceCK.qk = Part6.electricPotentialDifference := rfl

end PropertyKindCalculus.Tests.Iso80000.ExtentSeal

end Blanket
