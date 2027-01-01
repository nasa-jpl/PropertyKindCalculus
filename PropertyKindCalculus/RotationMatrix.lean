/-
# Proper rotations in three dimensions (NAIF, Rotations Required Reading)

The columns are orthonormal and the determinant is +1. The latter excludes
reflections. All identities here hold over a commutative ring. An orthonormal
basis is understood throughout when interpreting a matrix as a rotation.
-/
module

public import PropertyKindCalculus.Frame
import all PropertyKindCalculus.Frame

@[expose] public section Interface

namespace PropertyKindCalculus

namespace RotationMatrix

variable {R : Type} [Lean.Grind.CommRing R]

/-- NAIF, "Validating a rotation matrix". The scalar triple product of the columns. -/
def det (m : Fin 3 → Fin 3 → R) : R :=
  m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) +
  m 0 1 * (m 1 2 * m 2 0 - m 1 0 * m 2 2) +
  m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0)

/-- NAIF, "Composition of rotations". The rightmost factor acts first. -/
def product (a b : Fin 3 → Fin 3 → R) (i j : Fin 3) : R :=
  a i 0 * b 0 j + a i 1 * b 1 j + a i 2 * b 2 j

end RotationMatrix

/-- NAIF, "Definition of rotation and orthogonal matrix" and "Validating a
rotation matrix". These are exact conditions, without a numerical tolerance. -/
structure RotationMatrix (R : Type) [Lean.Grind.CommRing R] where
  entry : Fin 3 → Fin 3 → R
  orthogonal : ∀ i j, entry 0 i * entry 0 j + entry 1 i * entry 1 j +
    entry 2 i * entry 2 j = if i = j then 1 else 0
  det_one : RotationMatrix.det entry = 1

namespace RotationMatrix

variable {R : Type} [Lean.Grind.CommRing R]
local notation "Mat" => Fin 3 → Fin 3 → R

theorem ext {a b : RotationMatrix R} (h : a.entry = b.entry) : a = b := by
  cases a; cases b; grind

private theorem assoc (a b c : Mat) :
    product (product a b) c = product a (product b c) := by
  funext i j
  simp only [product]
  grind

private def eye (i j : Fin 3) : R := if i = j then 1 else 0

private theorem left_id (a : Mat) : product eye a = a := by
  funext i j
  match i with
  | 0 | 1 | 2 => simp [product, eye] <;> grind

private theorem right_id (a : Mat) : product a eye = a := by
  funext i j
  match j with
  | 0 | 1 | 2 => simp [product, eye] <;> grind

private theorem transpose_mul_self (m : RotationMatrix R) :
    product (flip m.entry) m.entry = eye := funext fun i => funext (m.orthogonal i)

private def adj (m : RotationMatrix R) (c r : Fin 3) : R :=
  m.entry (r+1) (c+1) * m.entry (r+2) (c+2) -
  m.entry (r+1) (c+2) * m.entry (r+2) (c+1)

private theorem mul_adj (m : RotationMatrix R) : product m.entry m.adj = eye := by
  have h := m.det_one
  unfold det at h
  funext r c
  match r, c with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [adj, product, eye] <;> grind

private theorem transpose_eq_adj (m : RotationMatrix R) : flip m.entry = m.adj := by
  calc
    _ = product (flip m.entry) eye := (right_id _).symm
    _ = m.adj := by rw [← m.mul_adj, ← assoc, transpose_mul_self, left_id]

/-- Each column is the cross product of the next two, cyclically. In
particular the third is the cross product of the first two (NAIF,
"Validating a rotation matrix"). -/
theorem right_handed (m : RotationMatrix R) (i j : Fin 3) :
    m.entry i j = m.entry (i+1) (j+1) * m.entry (i+2) (j+2) -
      m.entry (i+1) (j+2) * m.entry (i+2) (j+1) := by
  exact congrFun (congrFun m.transpose_eq_adj j) i

/-- NAIF, "Inverses of rotation matrices". The rows are orthonormal too. -/
theorem rows (m : RotationMatrix R) (i j : Fin 3) :
    m.entry i 0 * m.entry j 0 + m.entry i 1 * m.entry j 1 +
    m.entry i 2 * m.entry j 2 = if i = j then 1 else 0 := by
  have h : product m.entry (flip m.entry) = eye := by
    rw [m.transpose_eq_adj, m.mul_adj]
  exact congrFun (congrFun h i) j

/-- NAIF, "Inverses of rotation matrices". -/
def transpose (m : RotationMatrix R) : RotationMatrix R where
  entry := flip m.entry
  orthogonal := m.rows
  det_one := by
    have h := m.det_one
    simp only [det, flip] at *
    grind

/-- NAIF, "Composition of rotations". -/
def comp (a b : RotationMatrix R) : RotationMatrix R where
  entry := product a.entry b.entry
  orthogonal := by
    have t : flip (product a.entry b.entry) = product (flip b.entry) (flip a.entry) := by
      funext i j
      simp only [product, flip]
      grind
    have h : product (flip (product a.entry b.entry)) (product a.entry b.entry) = eye := by
      rw [t, assoc, ← assoc (flip a.entry), transpose_mul_self, left_id, transpose_mul_self]
    exact fun i j => congrFun (congrFun h i) j
  det_one := by
    suffices det (product a.entry b.entry) = det a.entry * det b.entry by
      rw [this, a.det_one, b.det_one]
      grind
    simp only [det, product]
    grind

/-- NAIF, "Definition of rotation and orthogonal matrix". The rotation
represented by a matrix is its action on vectors in the chosen basis. -/
def act (m : RotationMatrix R) (v : Fin 3 → R) (i : Fin 3) : R :=
  m.entry i 0 * v 0 + m.entry i 1 * v 1 + m.entry i 2 * v 2

theorem comp_act (a b : RotationMatrix R) (v : Fin 3 → R) :
    (a.comp b).act v = a.act (b.act v) := by
  funext i
  simp only [act, comp, product]
  grind

theorem transpose_act (a : RotationMatrix R) (v : Fin 3 → R) :
    a.transpose.act (a.act v) = v := by
  rw [← comp_act]
  funext i
  change product (flip a.entry) a.entry i 0 * v 0 +
    product (flip a.entry) a.entry i 1 * v 1 +
    product (flip a.entry) a.entry i 2 * v 2 = v i
  rw [transpose_mul_self]
  match i with
  | 0 | 1 | 2 => simp [eye] <;> grind

theorem act_injective {a b : RotationMatrix R} (h : a.act = b.act) : a = b := by
  apply ext
  funext i j
  have e := congrFun (congrFun h (fun k => if k = j then 1 else 0)) i
  match j with
  | 0 | 1 | 2 => simp [act] at e <;> grind

theorem unique_composition (a b : RotationMatrix R) :
    ∃ c : RotationMatrix R, c.act = a.act ∘ b.act ∧
      ∀ d : RotationMatrix R, d.act = a.act ∘ b.act → d = c := by
  have h : (a.comp b).act = a.act ∘ b.act := funext (a.comp_act b)
  exact ⟨a.comp b, h, fun _ e => act_injective (e.trans h.symm)⟩

/-- NAIF, "Composition of rotations". Use an exact rotation as a frame change. -/
def toFrameChange (a : RotationMatrix R) (f g : Frame) : FrameChange 3 R f g := ⟨a.entry⟩

theorem frame_action (a : RotationMatrix R) (f g : Frame) :
    (a.toFrameChange f g).IsOrthonormal ∧ (a.toFrameChange f g).mulVec = a.act := by
  constructor
  · intro i j
    have h := a.orthogonal i j
    simp [toFrameChange] at *
    grind
  · funext v i
    simp [FrameChange.mulVec, toFrameChange, act]
    grind

end RotationMatrix
end PropertyKindCalculus
end Interface
