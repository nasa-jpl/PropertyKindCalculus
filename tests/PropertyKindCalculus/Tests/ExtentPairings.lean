/-
# Every extent pairing of the library, with its source

A pairing of a point kind with its extent kind that is neither checked nor derived is stated on the
authority of a source. This file pins the full list, so that a new pairing, or a changed source, is
a change to this file. `lake exe unused-audit --gate` fails when a module of the library registers a
pairing and is not imported here.

The second list says which pairings have had their dimensions compared.
-/

module

public import PropertyKindCalculus
public import PropertyKindCalculus.Paradigm.PlatformKinds
public import PropertyKindCalculus.Iso80000
public import PropertyKindCalculus.Iso80000.ClockedTime
public import PropertyKindCalculus.Iso80000.PlatformSizing
public import ForPhysLib
meta import PropertyKindCalculus.ExtentDimension

@[expose] public section Blanket

/--
info: 4 extent pairing(s) on authority:
PropertyKindCalculus.Examples.HarmonicOscillator.Attempt4.absoluteEnergy_extent: PropertyKindCalculus.Examples.HarmonicOscillator.Attempt4.absoluteEnergy.kind LTMCTDimensionBase → PropertyKindCalculus.Examples.HarmonicOscillator.Attempt4.energyDifference.kind LTMCTDimensionBase [ForPhysLib/REQUIREMENTS.md, MR5]
PropertyKindCalculus.Iso80000.Part6.electricPotential_extent: PropertyKindCalculus.Iso80000.Part6.electricPotential.kind LTMCTDimensionBase → PropertyKindCalculus.Iso80000.Part6.electricPotentialDifference.kind LTMCTDimensionBase [IEC 80000-6, 6-11.2]
PropertyKindCalculus.Paradigm.Clocked.timestamp_extent: PropertyKindCalculus.Paradigm.Clocked.timestamp → PropertyKindCalculus.Paradigm.Clocked.duration [ISO 80000-3, 3-9]
PropertyKindCalculus.Paradigm.Platform.monotonicTimestamp_extent: PropertyKindCalculus.Paradigm.Platform.monotonicTimestamp → PropertyKindCalculus.Paradigm.Platform.elapsedTime [ISO 80000-3, 3-9]
-/
#guard_msgs (whitespace := lax) in #extent_pairings

/--
info: dimensions of the extent pairings:
[equal] PropertyKindCalculus.Examples.HarmonicOscillator.Attempt4.absoluteEnergy_extent
[equal] PropertyKindCalculus.Iso80000.Part6.electricPotential_extent
[equal] PropertyKindCalculus.Paradigm.Clocked.timestamp_extent
[equal] PropertyKindCalculus.Paradigm.Platform.monotonicTimestamp_extent
-/
#guard_msgs (whitespace := lax) in #extent_pairing_dimensions

-- The interval about an absolute energy takes an energy difference as its half-width.
open PropertyKindCalculus PropertyKindCalculus.Examples.HarmonicOscillator.Attempt4 in
#guard_msgs (error) in
#check fun (e : Quantity absoluteEnergy.kind Int) (d : Quantity energyDifference.kind Int) =>
  absoluteEnergy_extent.about e d

end Blanket
