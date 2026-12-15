/-
# Validation probes — frames and variance (R20)

Inhabitation and axiom-profile probes for the structural half of value representation: the
frame index, the variance index, and what survives a change of frame.

**The non-vacuity boundary here is the rotation.** `dot_toFrameVector` is easy to satisfy
*vacuously* with the identity change of frame, which is orthonormal and moves nothing — the
theorem would then be exercised on a case where both sides are the same expression. The
witness below is therefore a rotation that genuinely mixes: the Pythagorean turn
`cos θ = 3/5`, `sin θ = 4/5` applied to `v = (3, 4)` gives `(−7/5, 24/5)`, so **both**
components change, and `#guard`-style equalities on them are `norm_num`-decidable because
every entry is rational. The invariance is then applied where the components have actually
moved, and `component_not_invariant`'s companion probe shows the same rotation changing a
component — the two together are the requirement.

The other boundary is the scalar gate. `Quantity.mul` at a numerical-array carrier is the
error R20 exists downstream of (a Hadamard product signed as a product of kinds), and the
probe for it is a `#check_failure`: the absence of `ScalarCarrier (Fin 2 → ℝ)` is what makes
the ill-formed term fail to elaborate, so a regression that added such an instance would
show up here rather than as a wrong answer somewhere else.
-/

module

public import PropertyKindCalculus.FrameReal
meta import PropertyKindCalculus.FrameReal
-- Private scope only: the checks below reduce through bodies sealed in the core
-- library; `import all` gives this file the reduction without exposing them.
import all PropertyKindCalculus.Frame

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.Frames

open PropertyKindCalculus

/-- Velocity, a ratio kind. -/
def velK : KindOfProperty := { id := "velocity", scale := .ratio }
/-- Speed squared, the kind a velocity contracted with itself lands at. -/
def speedSqK : KindOfProperty := { id := "speed squared", scale := .ratio }
theorem vv : ProductKind velK velK speedSqK := ProductKind.ofRatio _ _ _

/-- The two frames of the probes. -/
inductive ProbeFrame where
  /-- The laboratory frame. -/
  | lab
  /-- A frame rotated relative to it. -/
  | rot
deriving DecidableEq, Repr

/-- The Pythagorean rotation `[[3/5, −4/5], [4/5, 3/5]]` — orthonormal, rational, and *not*
the identity, which is what makes the probes below non-vacuous. -/
noncomputable def turn {φ : Type} (f g : φ) : FrameChange 2 ℝ f g :=
  ⟨fun i j => if i = 0 then (if j = 0 then 3/5 else -(4/5))
              else (if j = 0 then 4/5 else 3/5)⟩

theorem turn_isOrthonormal {φ : Type} (f g : φ) : (turn f g).IsOrthonormal := by
  rw [isOrthonormal_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [turn, Fin.sum_univ_succ] <;> norm_num

/-- The kernel: the laboratory frame is inertial, and the rotated frame is defined by the
transpose of the turn, which takes its components back to the laboratory frame. -/
noncomputable def kernel : FrameKernel ProbeFrame 2 ℝ where
  definition
    | .lab => .inertial
    | .rot => .fixedOffset .lab (turn ProbeFrame.lab ProbeFrame.rot).transpose
  depth := 1

/-- The laboratory frame. -/
noncomputable def lab : kernel.Frame := ⟨.lab⟩
/-- A frame rotated relative to it. -/
noncomputable def rot : kernel.Frame := ⟨.rot⟩

theorem kernel_grounded : kernel.Grounded := by
  intro f; cases f <;> simp [kernel, FrameKernel.GroundedWithin]

theorem kernel_isOrthonormal : kernel.IsOrthonormal := by
  intro f
  cases f
  · simp [kernel]
  · exact (turn_isOrthonormal ProbeFrame.lab ProbeFrame.rot).transpose

/-- The kernel's change from the laboratory frame to the rotated frame is the turn. -/
theorem change_eq_turn : kernel.change lab rot = turn lab rot :=
  change_to_fixedOffset (f := ProbeFrame.rot) kernel_isOrthonormal kernel_grounded rfl

/-- A velocity `(3, 4)`, read in the laboratory frame. -/
noncomputable def vLab : InFrame lab .vector velK (Fin 2 → ℝ) :=
  ⟨⟨fun i => if i = 0 then 3 else 4⟩⟩

/-- The same velocity read in the rotated frame. -/
noncomputable def vRot : InFrame rot .vector velK (Fin 2 → ℝ) :=
  InFrame.toFrameVector rot vLab

/-! ## The rotation genuinely moves both components

Without these two facts the invariance probe below would be vacuous. -/

theorem vRot_zero : vRot.components 0 = -(7/5) := by
  simp [vRot, vLab, InFrame.toFrameVector, change_eq_turn, FrameChange.mulVec,
    InFrame.components, turn, sumFin]
  norm_num

theorem vRot_one : vRot.components 1 = 24/5 := by
  simp [vRot, vLab, InFrame.toFrameVector, change_eq_turn, FrameChange.mulVec,
    InFrame.components, turn, sumFin]
  norm_num

/-! ## R20 — inhabitation

The capstone applied to a concrete non-identity orthonormal change: the contraction agrees
across frames even though neither component does. -/

theorem r20_dot_invariant :
    (InFrame.dot vv vRot vRot).components = (InFrame.dot vv vLab vLab).components :=
  dot_toFrameVector kernel_isOrthonormal rot vv vLab vLab

/-- And the shared value is `3² + 4² = 25`, so the equality above is between two computations
that both had to happen rather than between two copies of one expression. -/
theorem r20_dot_value : (InFrame.dot vv vLab vLab).components = 25 := by
  simp [InFrame.dot, InFrame.components, vLab]
  norm_num

/-- The other half, on the same witness: a component is not invariant. -/
theorem r20_component_moves : vRot.components 0 ≠ vLab.components 0 := by
  rw [vRot_zero]
  simp [vLab, InFrame.components]
  norm_num

/-- The first rotated coordinate needs the second laboratory coordinate. -/
example (keep : Finset (Fin 2)) (h : 1 ∉ keep) :
    ¬ ∃ read : (↥keep → ℝ) → ℝ, ∀ v : Fin 2 → ℝ,
      read (fun i => v i.val) = (kernel.change lab rot).mulVec v 0 := by
  intro recover
  have zero := (FrameLaws.component_recovery_iff _ _ _).mp recover 1 h
  rw [change_eq_turn] at zero
  norm_num [turn] at zero

/-! ## R20 — the frame index does its job

Two readings of one quantity in two frames have different types, so their sum is not a wrong
answer but a non-expression. Likewise the variance index: the vector law does not apply to a
scalar reading. -/

#check_failure (InFrame.add (DifferenceKind.ofScale) vLab vRot)
#check_failure (fun (m : InFrame lab .scalar velK ℝ) => InFrame.toFrameVector rot m)

/-! ## R20 — a coordinate is not a scalar

A component of a vector is one number, like a scalar, but it belongs to its frame. The
scalar product is carried to another frame unchanged; the component is refused. -/

noncomputable example : InFrame rot .scalar speedSqK ℝ :=
  InFrame.toFrameScalar (InFrame.dot vv vLab vLab)
noncomputable example : InFrame lab .coordinate velK ℝ := vLab.component 0
#check_failure (InFrame.toFrameScalar (g := rot) (vLab.component 0))

/-! ## R20 — a change of frame is not the caller's to supply

`toFrameVector` takes the frame to read in. A matrix in that position does not elaborate, and
neither does a bare frame name, which no kernel relates to anything. -/

#check_failure (InFrame.toFrameVector (turn lab rot) vLab)
#check_failure (fun (x : InFrame (Frame.mk "laboratory") .vector velK (Fin 2 → ℝ)) =>
  InFrame.toFrameVector (Frame.mk "rotated") x)

/-! ## R20 — the scalar gate

`Quantity.mul` at a numerical-array carrier would sign the componentwise product as a product
of kinds. The absence of `ScalarCarrier (Fin 2 → ℝ)` is what refuses it. -/

#check_failure (fun (x y : Quantity velK (Fin 2 → ℝ)) => Quantity.mul vv x y)

/-- And the gate is not a blanket refusal — the scalar carriers still multiply. -/
noncomputable example (x y : Quantity velK ℝ) : Quantity speedSqK ℝ := Quantity.mul vv x y

/-! ## Axiom profiles

A proof silently relocated behind a `sorry` emits no warning on its caller; only the axiom set
reveals it. -/

/-- info: 'PropertyKindCalculus.dot_toFrameVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dot_toFrameVector

/-- info: 'PropertyKindCalculus.normSq_toFrameVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms normSq_toFrameVector

/-- info: 'PropertyKindCalculus.toFrameVector_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms toFrameVector_self

/-- info: 'PropertyKindCalculus.change_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms change_comp

/-- info: 'PropertyKindCalculus.change_fixedOffset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms change_fixedOffset

/-- info: 'PropertyKindCalculus.pooled_recovery_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pooled_recovery_iff

/-- info: 'PropertyKindCalculus.FrameLaws.component_recovery_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FrameLaws.component_recovery_iff

/-- info: 'PropertyKindCalculus.toFrameVector_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms toFrameVector_comp

/-- info: 'PropertyKindCalculus.component_not_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms component_not_invariant

/-- info: 'PropertyKindCalculus.sumFin_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumFin_eq_sum

end PropertyKindCalculus.Tests.Frames

end Blanket
