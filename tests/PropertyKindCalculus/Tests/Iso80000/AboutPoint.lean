/-
# Validation probes — the interval-scale entries of the catalogue as half-widths (#164)

Two entries of the catalogue are interval-scale: Celsius temperature (5-2), whose zero is the
ice point, and electric potential (6-11.1), whose zero is a gauge choice. Neither is paired
with an extent kind, so no interval about one of them can be built with `about`: the same-kind
constructor refuses both. Their ratio-scale neighbors of the same dimension are accepted.
-/

module

public import PropertyKindCalculus.Iso80000
public import PropertyKindCalculus.Bounds
import all PropertyKindCalculus.Iso80000.Part5
import all PropertyKindCalculus.Iso80000.Part6

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.Iso80000.AboutPoint

open PropertyKindCalculus PropertyKindCalculus.Iso80000

/--
error: could not synthesize default value for parameter 'ratioScale' using tactics
---
error: the kind of the center is not known to be ratio scale. Below ratio scale the zero is a convention, so a quantity of that kind is a point, not an extent, and cannot be the half-width. Give the half-width at the extent kind (`LevelKind.about`, `ClockedTime.about`, `ExtentKind.about`)
t : Quantity (Part5.celsiusTemperature.kind LTMCTDimensionBase) ℤ
⊢ (Part5.celsiusTemperature.kind LTMCTDimensionBase).IsRational
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (t : Quantity Part5.celsiusTemperature.kind Int) => IccQ.about t t

/--
error: could not synthesize default value for parameter 'ratioScale' using tactics
---
error: the kind of the center is not known to be ratio scale. Below ratio scale the zero is a convention, so a quantity of that kind is a point, not an extent, and cannot be the half-width. Give the half-width at the extent kind (`LevelKind.about`, `ClockedTime.about`, `ExtentKind.about`)
v : Quantity (Part6.electricPotential.kind LTMCTDimensionBase) ℤ
⊢ (Part6.electricPotential.kind LTMCTDimensionBase).IsRational
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (v : Quantity Part6.electricPotential.kind Int) => IccQ.about v v

-- The refusals are about the scale, not a body that cannot be unfolded.
example : Part5.celsiusTemperature.kind.scale = .interval := rfl
example : Part6.electricPotential.kind.scale = .interval := rfl

-- Same dimensions, a true zero: accepted.
#check fun (t : Quantity Part5.thermodynamicTemperature.kind Int) => IccQ.about t t
#check fun (v : Quantity Part6.electricPotentialDifference.kind Int) => IccQ.about v v

end PropertyKindCalculus.Tests.Iso80000.AboutPoint

end Blanket
