/-
# The dimension check of an extent pairing

Two points and what separates them have one dimension: a difference of readings in seconds is in
seconds. The command `extent_pairing` (`PropertyKindCalculus.ExtentRegistry`) lives in the core,
which has no dimensions, so the check is here. It runs in two places:

  * **at registration**, in every module that imports the dimension layer: `extent_pairing` refuses
    a pairing whose two kinds have different dimensions (and refuses to run there without this
    module);
  * **afterward**, by `#extent_pairing_dimensions`, over every pairing in the environment. This
    covers the pairings registered in the core, and the dimensions declared after the pairing.

**What it covers.** A kind has a dimension when a `DimensionedKind LTMCTDimensionBase` declaration
in the environment pairs it with one; the resolution is the one of `#kind_dimensional_coverage`.
A pairing with a kind that has no such declaration, or one over another base only, is not checked:
it is accepted at registration, and `#extent_pairing_dimensions` lists it as `NOT CHECKED` with
the kind that has no dimension.
-/

module

public import PropertyKindCalculus.DimensionalCoverage
public import PropertyKindCalculus.ExtentRegistry
public meta import PropertyKindCalculus.ExtentRegistry

set_option compiler.relaxedMetaCheck true

@[expose] public section Blanket

namespace PropertyKindCalculus.ExtentDimension

open Lean Meta DimensionalCoverage

/-- What the dimension layer says of a pairing. -/
inductive Verdict where
  /-- The two kinds have one dimension. -/
  | agree
  /-- The two kinds have different dimensions. -/
  | differ
  /-- Two declarations give this kind different dimensions. -/
  | conflict (kind : Expr)
  /-- No declaration gives this kind a dimension. -/
  | undimensioned (kind : Expr)

/-- Compare the dimensions of the two kinds of a pairing. -/
def verdict (point extent : Expr) : MetaM Verdict := do
  let dks ← dimensionedKindDecls
  let gens ← generatorCtors
  let cache ← IO.mkRef {}
  match ← resolveKind dks gens cache point, ← resolveKind dks gens cache extent with
  | .conflict, _ => return .conflict point
  | _, .conflict => return .conflict extent
  | .missing, _ => return .undimensioned point
  | _, .missing => return .undimensioned extent
  | .ok a, .ok b => return if ← dimsAgree gens a b then .agree else .differ

/-- The check at registration. A kind without a dimension is let through. -/
def check (point extent : Expr) : MetaM Unit := do
  match ← verdict point extent with
  | .agree | .undimensioned _ => return
  | .differ => throwError "the point kind{indentExpr point}\nand the extent kind{indentExpr extent}\n\
      have different dimensions: what separates two points has the dimension of the points"
  | .conflict k => throwError "two declarations give the kind{indentExpr k}\ndifferent dimensions, \
      so the pairing cannot be checked"

initialize extentPairingChecks.modify (·.push check)

open Elab Command in
/-- `#extent_pairing_dimensions` compares the two dimensions of every registered pairing in the
environment. It lists them, sorted, and fails when two dimensions differ. -/
elab "#extent_pairing_dimensions" : command => liftTermElabM do
  let mut lines := #[]
  let mut bad := false
  for e in extentPairings (← getEnv) do
    match ← verdict e.point e.extent with
    | .agree => lines := lines.push s!"[equal] {e.decl}"
    | .undimensioned k => lines := lines.push s!"NOT CHECKED {e.decl}: no dimension for {← ppExpr k}"
    | .conflict k => lines := lines.push s!"CONFLICTING {e.decl}: {← ppExpr k}"; bad := true
    | .differ => lines := lines.push s!"DIFFERENT {e.decl}"; bad := true
  let report := "dimensions of the extent pairings:\n" ++ "\n".intercalate (lines.qsort (· < ·)).toList
  if bad then throwError report else logInfo report

end PropertyKindCalculus.ExtentDimension

end Blanket
