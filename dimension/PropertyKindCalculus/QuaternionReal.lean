/-
# Exactly two SPICE quaternions per rotation

NAIF Rotations Required Reading, Quaternion multiplication, Assertion 2.
The polynomial laws are in FrameQuaternion. Here existence needs a square
root, and counting the two distinct signs needs a nontrivial ordered field.
-/
module

public import PropertyKindCalculus.FrameQuaternion
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import all PropertyKindCalculus.FrameQuaternion
import all PropertyKindCalculus.RotationMatrix

@[expose] public section Blanket

namespace PropertyKindCalculus.SpiceQuaternion

noncomputable section

private def pivot (m : RotationMatrix ℝ) : ℝ :=
  1 + m.entry 0 0 + m.entry 1 1 + m.entry 2 2

/-- Rotations Required Reading, "Finding a quaternion that represents a
matrix". Four times the scalar component times the sought quaternion. -/
private def candidate (m : RotationMatrix ℝ) : SpiceQuaternion ℝ :=
  ⟨pivot m, m.entry 2 1 - m.entry 1 2, m.entry 0 2 - m.entry 2 0,
    m.entry 1 0 - m.entry 0 1⟩

private theorem candidate_spec (m : RotationMatrix ℝ) :
    (candidate m).normSq = 4 * pivot m ∧
    ∀ i j, (candidate m).entries i j = 4 * pivot m * m.entry i j := by
  have r00 := m.rows 0 0
  have r01 := m.rows 0 1
  have r02 := m.rows 0 2
  have r11 := m.rows 1 1
  have r12 := m.rows 1 2
  have r22 := m.rows 2 2
  have c00 := m.orthogonal 0 0
  have c01 := m.orthogonal 0 1
  have c02 := m.orthogonal 0 2
  have c11 := m.orthogonal 1 1
  have c12 := m.orthogonal 1 2
  have c22 := m.orthogonal 2 2
  have k00 := m.right_handed 0 0
  have k01 := m.right_handed 0 1
  have k02 := m.right_handed 0 2
  have k10 := m.right_handed 1 0
  have k11 := m.right_handed 1 1
  have k12 := m.right_handed 1 2
  have k20 := m.right_handed 2 0
  have k21 := m.right_handed 2 1
  have k22 := m.right_handed 2 2
  norm_num [Fin.add_def] at *
  constructor
  · simp only [candidate, normSq, pivot]
    linear_combination r00 + r11 + r22 - 2*k00 - 2*k11 - 2*k22
  intro i j
  fin_cases i <;> fin_cases j <;> simp [candidate, entries, three, pivot]
  · linear_combination -2*c00 - 2*k00 + 2*k11 + 2*k22 - r00 + r11 + r22
  · linear_combination -2*c01 - 2*k01 - 2*k10 - 2*r01
  · linear_combination -2*c02 - 2*k02 - 2*k20 - 2*r02
  · linear_combination -2*c01 - 2*k01 - 2*k10 - 2*r01
  · linear_combination -2*c11 + 2*k00 - 2*k11 + 2*k22 + r00 - r11 + r22
  · linear_combination -2*c12 - 2*k12 - 2*k21 - 2*r12
  · linear_combination -2*c02 - 2*k02 - 2*k20 - 2*r02
  · linear_combination -2*c12 - 2*k12 - 2*k21 - 2*r12
  · linear_combination -2*c22 + 2*k00 + 2*k11 - 2*k22 + r00 + r11 - r22


private theorem exists_of_pivot (m : RotationMatrix ℝ) (h : 0 < pivot m) :
    ∃ q, Represents q m := by
  let s := Real.sqrt (4 * pivot m)
  have h4 : 0 < 4 * pivot m := by linarith
  have hs : s ≠ 0 := (Real.sqrt_pos.2 h4).ne'
  have sq : s^2 = 4 * pivot m := Real.sq_sqrt h4.le
  obtain ⟨hn, he⟩ := candidate_spec m
  generalize candidate m = p at *
  let q : SpiceQuaternion ℝ := ⟨p.scalar/s, p.vector1/s, p.vector2/s, p.vector3/s⟩
  refine ⟨q, ?_, ?_⟩
  · have e : q.normSq * s^2 = p.normSq := by
      simp only [normSq, q]
      field_simp
    rw [hn, ← sq] at e
    exact mul_right_cancel₀ (pow_ne_zero 2 hs) (e.trans (one_mul _).symm)
  · funext i j
    have e : q.entries i j * s^2 = p.entries i j := by
      fin_cases i <;> fin_cases j <;> simp [q, entries, three] <;> field_simp
    rw [he, ← sq, mul_comm (s^2)] at e
    exact mul_right_cancel₀ (pow_ne_zero 2 hs) e

private theorem shift (m : RotationMatrix ℝ) (p : SpiceQuaternion ℝ) (hp : p.normSq = 1)
    (h : 0 < pivot ((p.toMatrix hp).comp m)) : ∃ q, Represents q m := by
  let n := p.toMatrix hp
  have hn : p.Represents n := ⟨hp, rfl⟩
  obtain ⟨q, hq⟩ := exists_of_pivot (n.comp m) h
  have cancel : n.transpose.comp (n.comp m) = m := by
    apply RotationMatrix.act_injective
    funext v
    rw [RotationMatrix.comp_act, RotationMatrix.comp_act, RotationMatrix.transpose_act]
  exact ⟨p.conj.mul q, cancel ▸ hn.conj.mul hq⟩

/-- Existence includes half turns. Precomposing with the three coordinate
half turns gives four possible pivots whose sum is 4, so one is positive.
Undo the extra turn with the conjugate after constructing the quaternion. -/
theorem exists_representative (m : RotationMatrix ℝ) : ∃ q, Represents q m := by
  let x : SpiceQuaternion ℝ := ⟨0, 1, 0, 0⟩
  let y : SpiceQuaternion ℝ := ⟨0, 0, 1, 0⟩
  let z : SpiceQuaternion ℝ := ⟨0, 0, 0, 1⟩
  have hx : x.normSq = 1 := by simp [x, normSq]
  have hy : y.normSq = 1 := by simp [y, normSq]
  have hz : z.normSq = 1 := by simp [z, normSq]
  by_cases h : 0 < pivot m
  · exact exists_of_pivot m h
  by_cases h₁ : 0 < pivot ((x.toMatrix hx).comp m)
  · exact shift m x hx h₁
  by_cases h₂ : 0 < pivot ((y.toMatrix hy).comp m)
  · exact shift m y hy h₂
  apply shift m z hz
  simp [x, y, z, pivot, RotationMatrix.comp, RotationMatrix.product,
    toMatrix, entries, three] at h h₁ h₂ ⊢
  linarith

/-- Rotations Required Reading, Quaternion multiplication, Assertion 2.
The relative quaternion p* q has identity matrix, hence zero vector part. -/
theorem same_matrix {p q : SpiceQuaternion ℝ} {m : RotationMatrix ℝ}
    (hp : p.Represents m) (hq : q.Represents m) : q = p ∨ q = -p := by
  let u := p.conj.mul q
  have hu : u.normSq = 1 := (hp.conj.mul hq).unit
  have e : u.entries = (SpiceQuaternion.mk (1 : ℝ) 0 0 0).entries := by
    unfold u
    rw [entries_mul, hq.2, ← hp.2, ← entries_mul, conj_mul, hp.unit]
  have d (i : Fin 3) := congrFun (congrFun e i) i
  have a := d 0
  have b := d 1
  have c := d 2
  simp [entries, three, normSq] at a b c hu
  have s : u.scalar^2 = 1 := by nlinarith
  have v₁ : u.vector1 = 0 := by nlinarith
  have v₂ : u.vector2 = 0 := by nlinarith
  have v₃ : u.vector3 = 0 := by nlinarith
  have restore : p.mul u = q := mul_conj_cancel p q hp.unit
  rw [← restore]
  rcases sq_eq_one_iff.mp s with hs | hs
  · left
    simp [mul, hs, v₁, v₂, v₃]
  · right
    change _ = mk (-p.scalar) (-p.vector1) (-p.vector2) (-p.vector3)
    simp [mul, hs, v₁, v₂, v₃]

/-- Exactly two distinct representatives for every rotation, counted
within the SPICE style. Matrix equality and action equality coincide by
RotationMatrix.act_injective. -/
theorem rotation_has_two_quaternions (m : RotationMatrix ℝ) :
    ∃ p : SpiceQuaternion ℝ, p ≠ -p ∧ ∀ q, q.RepresentsRotation m.act ↔ q = p ∨ q = -p := by
  obtain ⟨p, hp⟩ := exists_representative m
  refine ⟨p, ?_, fun q => ⟨fun h => same_matrix hp h.matrix, ?_⟩⟩
  · intro h
    have hu := hp.unit
    change p = mk (-p.scalar) (-p.vector1) (-p.vector2) (-p.vector3) at h
    cases p
    simp only [mk.injEq, normSq] at h hu
    grind
  · rintro (rfl | rfl)
    · exact ⟨m, hp, rfl⟩
    · exact ⟨m, hp.neg, rfl⟩

end
end PropertyKindCalculus.SpiceQuaternion
end Blanket
