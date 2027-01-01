/-
# Two modules that give one point kind two extent kinds

Each of the two imported files registers its pairing without seeing the other. Registration cannot
refuse that, so the list does, in the first file that imports both.
-/

module

public import PropertyKindCalculus.Tests.Core.ExtentPairingLeft
public import PropertyKindCalculus.Tests.Core.ExtentPairingRight
meta import PropertyKindCalculus.ExtentRegistry

@[expose] public section Blanket

/--
error: a point kind has one extent kind, and these pairings give one of them two:
  PropertyKindCalculus.Tests.ExtentPairingLeft.mark_extent (PropertyKindCalculus.Tests.Core.ExtentPairingLeft) and PropertyKindCalculus.Tests.ExtentPairingRight.mark_extent (PropertyKindCalculus.Tests.Core.ExtentPairingRight)
-/
#guard_msgs (whitespace := lax) in #extent_pairings

end Blanket
