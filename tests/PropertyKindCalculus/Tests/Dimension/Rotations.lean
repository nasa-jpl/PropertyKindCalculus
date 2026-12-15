/- R20. Discriminating cases for NAIF packages A and C. -/
module

public import PropertyKindCalculus.QuaternionReal
meta import PropertyKindCalculus.QuaternionReal
import all PropertyKindCalculus.RotationMatrix
import all PropertyKindCalculus.FrameQuaternion

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.Rotations

open SpiceQuaternion

-- Orthonormal columns alone would admit this reflection.
example : ¬ ∃ m : RotationMatrix Int,
    m.entry = three (three (-1) 0 0) (three 0 1 0) (three 0 0 1) := by
  rintro ⟨m, h⟩
  have e := m.det_one
  rw [h] at e
  revert e
  decide

-- A scaled non-unit quaternion cannot silently become a rotation.
example (m : RotationMatrix Int) : ¬ Represents ⟨2, 0, 0, 0⟩ m := by
  intro h
  have e := h.unit
  revert e
  decide

-- At a half turn, both representatives have zero scalar part.
example (p : SpiceQuaternion ℝ) (hp : p.scalar = 0) (hu : p.normSq = 1)
    (q : SpiceQuaternion ℝ) (h : q.Represents (p.toMatrix hu)) :
    q.scalar = 0 ∧ (q = p ∨ q = -p) := by
  have e := same_matrix (p := p) ⟨hu, rfl⟩ h
  refine ⟨?_, e⟩
  rcases e with rfl | rfl
  · exact hp
  · change -p.scalar = 0
    simp [hp]

-- Cyclic permutation (x,y,z) ↦ (z,x,y), and a half turn about x.
-- The two orders send the first basis vector to opposite directions.
example :
    let p : SpiceQuaternion ℝ := ⟨1/2, 1/2, 1/2, 1/2⟩
    let q : SpiceQuaternion ℝ := ⟨0, 1, 0, 0⟩
    (p.mul q).entries 1 0 = 1 ∧ (q.mul p).entries 1 0 = -1 := by
  norm_num [mul, entries, three]

-- In engineering style i j has the opposite cross term.
example :
    let i : EngineeringQuaternion Int := ⟨0, 1, 0, 0⟩
    let j : EngineeringQuaternion Int := ⟨0, 0, 1, 0⟩
    (i.mul j).vector3 = -1 ∧ (i.toSpice.mul j.toSpice).vector3 = 1 := by decide

#check_failure fun (q : EngineeringQuaternion Int) => SpiceQuaternion.mul q q

end PropertyKindCalculus.Tests.Rotations
end Blanket
