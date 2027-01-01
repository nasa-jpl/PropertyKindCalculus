/-
# How many observations, and with what error allowance?

Two alternative calibrations can each be distinguished by a dedicated
reading. A cheaper shared reading separates both by a smaller margin.
-/

module

public import PropertyKindCalculus.Uncertainty.RobustConformance
meta import PropertyKindCalculus.Uncertainty.RobustConformance
public import PropertyKindCalculus.Uncertainty.Evidence
meta import PropertyKindCalculus.Uncertainty.Evidence
import all PropertyKindCalculus.Bounds

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.RobustConformance

open PropertyKindCalculus.Uncertainty
open PropertyKindCalculus.Uncertainty.RobustConformance

def lengthKind : KindOfProperty := { id := "length", scale := .ratio }
def timeKind : KindOfProperty := { id := "time", scale := .ratio }

def reading (x : Int) (u : Nat) : Prediction lengthKind :=
  { estimate := ⟨⟨x⟩⟩, allowance := ⟨u⟩ }

-- Reject a dispersion in the estimate slot and an allowance of a different kind.
#check_failure (fun (d : Dispersion lengthKind Int) =>
  ({ estimate := d, allowance := ⟨0⟩ } : Prediction lengthKind))
#check_failure (fun (u : Quantity timeKind Nat) => window (reading 0 1) u)

local instance : DecidableEq (Quantity lengthKind Nat) := fun ⟨x⟩ ⟨y⟩ =>
  if h : x = y then isTrue (by cases h; rfl) else isFalse (by intro e; cases e; exact h rfl)

def calibration : Design lengthKind Nat Nat Nat where
  predict h t :=
    if h = 0 then reading 0 1
    else if t = 0 then reading 6 2
    else if t = h then reading (-12) 2
    else reading 0 2
  decision := id
  ref := 0
  models := [0, 1, 2]
  pool := [0, 1, 2]

-- With one reading, 6 > 1 + 2 + 2·1. With two, 12 > 1 + 2 + 2·4.
theorem one : select calibration 1 ⟨10⟩ = some (⟨1⟩, [0]) := by decide +kernel
theorem two : select calibration 2 ⟨10⟩ = some (⟨4⟩, [1, 2]) := by decide +kernel

-- At the smaller cap the shared reading is sufficient, so choose it alone.
example : select calibration 2 ⟨1⟩ = some (⟨1⟩, [0]) := by decide +kernel
example : select calibration 0 ⟨10⟩ = none := by decide +kernel
example : select { calibration with pool := [] } 2 ⟨10⟩ = none := by decide +kernel
example : select { calibration with decision := fun _ => true } 0 ⟨10⟩ =
    some (⟨10⟩, []) := by decide +kernel

-- Feed the Type A expansion of a repeated zero correction into every
-- reading. Round the reported half-width outwards to integral ticks.
-- The design is conditional on enclosure. No joint coverage is inferred.
private def withCorrection (step : Float) : Option (Design lengthKind Nat Nat Nat) := do
  let evidence ← typeA (k := lengthKind) [⟨-step⟩, ⟨0⟩, ⟨step⟩]
  let u ← evidence.expanded95
  let n ← (List.range 10).find? fun i => u.magnitude ≤ i.toFloat
  return { calibration with predict := fun h t =>
    { (calibration.predict h t) with allowance := ⟨n⟩ } }

-- U95 rounds up to two ticks, then three. At three the shared reading's
-- intervals touch, so only the pair of dedicated readings suffices.
#guard (withCorrection 0.5).any fun p => (select p 1 ⟨10⟩).any fun (e, ts) =>
  e.magnitude == 0 && ts == [0]
#guard (withCorrection 1.0).any fun p =>
  (select p 1 ⟨10⟩).isNone && (select p 2 ⟨10⟩).any fun (e, ts) =>
    e.magnitude == 2 && ts == [1, 2]

-- The nearest rival at setting 205394 in the six-stage example.
-- In millionths, the first common reading is −816192.
example : apart (reading (-872000) 0) (reading (-760384) 0) ⟨55807⟩ = true := by decide +kernel
example : apart (reading (-872000) 0) (reading (-760384) 0) ⟨55808⟩ = false := by decide +kernel

-- At the first common endpoint even a complete pool can be useless.
example : select { calibration with
    pool := [0]
    predict := fun h _ => if h = 0 then reading 0 1 else reading 3 2 } 1 ⟨0⟩ = none := by
  decide +kernel

/-- info: 'PropertyKindCalculus.Uncertainty.RobustConformance.apart_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms apart_iff

/-- info: 'PropertyKindCalculus.Uncertainty.RobustConformance.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms optimal

/-- info: 'PropertyKindCalculus.Uncertainty.RobustConformance.global_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms global_optimal

/-- info: 'PropertyKindCalculus.Uncertainty.RobustConformance.select_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms select_none

end PropertyKindCalculus.Tests.RobustConformance

end Blanket
