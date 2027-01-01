/-
# A probe pairing that `ExtentPairingConflict` reads together with another one
-/

module

public import PropertyKindCalculus.ExtentRegistry
meta import PropertyKindCalculus.ExtentRegistry

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.ExtentPairingRight

/-- The probe kind of points: the same kind in the two files. -/
def mark : KindOfProperty := { id := "probe: shared mark", scale := .interval }
/-- The extent kind this file pairs with it. -/
def extent : KindOfProperty := { id := "probe: extent, right", scale := .ratio }

/-- A probe pairing. -/
extent_pairing mark_extent : ExtentKind mark extent := cite "this file" "the only pairing"

end PropertyKindCalculus.Tests.ExtentPairingRight

end Blanket
