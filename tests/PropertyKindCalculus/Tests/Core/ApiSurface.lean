/-
# `#api_surface` — what the registry accepts and what it refuses

An entry is a resolved declaration with a reason. The three refusals are what make the registry a
record of intent rather than a way to silence the unused-declaration audit: a name that does not
resolve, a blank reason, a second entry for one declaration.
-/

module

public import PropertyKindCalculus.ApiSurface
meta import PropertyKindCalculus.ApiSurface

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.ApiSurface

/-- A probe: a conversion nothing calls. -/
def toNat (b : Bool) : Nat := if b then 1 else 0

#api_surface toNat "probe: the denotation of a flag as a count"

/-- error: Unknown constant `toInt` -/
#guard_msgs in
#api_surface toInt "a name that does not resolve fails the build"

/--
error: `#api_surface` on 'PropertyKindCalculus.Tests.ApiSurface.toNat' needs a reason: an entry without one silences the unused-declaration audit instead of recording an intent
-/
#guard_msgs in
#api_surface toNat "  "

/--
error: 'PropertyKindCalculus.Tests.ApiSurface.toNat' is already registered as API surface in PropertyKindCalculus.Tests.Core.ApiSurface: probe: the denotation of a flag as a count
-/
#guard_msgs in
#api_surface toNat "a second entry"

end PropertyKindCalculus.Tests.ApiSurface

end Blanket
