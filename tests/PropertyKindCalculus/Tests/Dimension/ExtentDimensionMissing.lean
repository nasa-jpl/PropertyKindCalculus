/-
# The registration does not run without its dimension check

The dimension layer is imported here and the check is not. The registration refuses to run, so a
pairing is not accepted unchecked because an import was forgotten.
-/

module

public import PropertyKindCalculus.Dimension
public import PropertyKindCalculus.Extent
meta import PropertyKindCalculus.ExtentRegistry

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.ExtentDimensionMissing

/-- A probe kind of points. -/
def mark : KindOfProperty := { id := "probe: unchecked mark", scale := .interval }
/-- A ratio-scale kind. -/
def gap : KindOfProperty := { id := "probe: unchecked gap", scale := .ratio }

/--
error: the dimension layer is imported and its check of a pairing is not: add `meta import PropertyKindCalculus.ExtentDimension`
-/
#guard_msgs (whitespace := lax) in
extent_pairing mark_extent : ExtentKind mark gap := cite "this file" "the pairing"

end PropertyKindCalculus.Tests.ExtentDimensionMissing

end Blanket
