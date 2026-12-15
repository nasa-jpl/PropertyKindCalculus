/-
# Fixed rotations in two quaternion styles

NAIF m2q_c, Particulars, "Quaternion Styles". The type selects the convention.
The scalar and vector parts have names, independent of their order on the wire.
There is no coercion between styles. Representation here requires unit length,
even though the numerical q2m_c routine can normalize a non-unit input.
-/
module

public import PropertyKindCalculus.RotationMatrix
import all PropertyKindCalculus.RotationMatrix

@[expose] public section Interface

namespace PropertyKindCalculus

/-- m2q_c, "SPICE Quaternion Multiplication Formula": scalar plus vector. -/
structure SpiceQuaternion (R : Type) where
  scalar : R
  vector1 : R
  vector2 : R
  vector3 : R

/-- m2q_c, "Relationship between SPICE and Engineering Quaternions".
In engineering list order the scalar comes last. -/
structure EngineeringQuaternion (R : Type) where
  scalar : R
  vector1 : R
  vector2 : R
  vector3 : R

variable {R : Type} [Lean.Grind.CommRing R]

namespace SpiceQuaternion

/-- m2q_c, Particulars: unit length means this sum is one. -/
def normSq (q : SpiceQuaternion R) : R :=
  q.scalar*q.scalar + q.vector1*q.vector1 + q.vector2*q.vector2 + q.vector3*q.vector3

instance : Neg (SpiceQuaternion R) where
  neg q := ⟨-q.scalar, -q.vector1, -q.vector2, -q.vector3⟩

/-- Rotations Required Reading, Quaternion arithmetic, Definitions: s − v. -/
def conj (q : SpiceQuaternion R) : SpiceQuaternion R :=
  ⟨q.scalar, -q.vector1, -q.vector2, -q.vector3⟩

/-- qxq_c, Particulars: (s t − v · w, s w + t v + v × w).
The product uses both arguments, as in the displayed formula and example. -/
def mul (p q : SpiceQuaternion R) : SpiceQuaternion R :=
  ⟨p.scalar*q.scalar - (p.vector1*q.vector1 + p.vector2*q.vector2 + p.vector3*q.vector3),
   p.scalar*q.vector1 + q.scalar*p.vector1 + (p.vector2*q.vector3 - p.vector3*q.vector2),
   p.scalar*q.vector2 + q.scalar*p.vector2 + (p.vector3*q.vector1 - p.vector1*q.vector3),
   p.scalar*q.vector3 + q.scalar*p.vector3 + (p.vector1*q.vector2 - p.vector2*q.vector1)⟩

theorem mul_assoc (p q r : SpiceQuaternion R) : (p.mul q).mul r = p.mul (q.mul r) := by
  simp only [mul, mk.injEq]
  grind

theorem conj_mul (q : SpiceQuaternion R) :
    q.conj.mul q = ⟨q.normSq, 0, 0, 0⟩ := by
  simp only [mul, conj, normSq, mk.injEq]
  grind

theorem mul_conj_cancel (p q : SpiceQuaternion R) (h : p.normSq = 1) :
    p.mul (p.conj.mul q) = q := by
  have e : p.mul p.conj = ⟨1, 0, 0, 0⟩ := by
    simp only [mul, conj, mk.injEq, normSq] at *
    grind
  rw [← mul_assoc, e]
  cases q
  simp only [mul, mk.injEq]
  grind

theorem normSq_mul (p q : SpiceQuaternion R) : (p.mul q).normSq = p.normSq * q.normSq := by
  simp only [mul, normSq]
  grind

/-- Three entries of a row, or three rows of the m2q_c matrix. -/
def three {α : Type} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

/-- m2q_c, "Associating SPICE Quaternions with Rotation Matrices".
The diagonal uses w²+x²+y²+z² in place of 1, equal for unit inputs.
This homogeneous form also respects multiplication before normalization. -/
def entries (q : SpiceQuaternion R) : Fin 3 → Fin 3 → R :=
  let ⟨w, x, y, z⟩ := q
  three (three (w*w+x*x-y*y-z*z) (2*(x*y-w*z)) (2*(x*z+w*y)))
        (three (2*(x*y+w*z)) (w*w-x*x+y*y-z*z) (2*(y*z-w*x)))
        (three (2*(x*z-w*y)) (2*(y*z+w*x)) (w*w-x*x-y*y+z*z))

theorem entries_mul (p q : SpiceQuaternion R) :
    (p.mul q).entries = RotationMatrix.product p.entries q.entries := by
  funext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [entries, mul, three, RotationMatrix.product] <;> grind

/-- q2m_c, Particulars. Both orthogonality and determinant +1 follow from
the polynomial, so constructing the rotation needs just one input proof. -/
def toMatrix (q : SpiceQuaternion R) (h : q.normSq = 1) : RotationMatrix R where
  entry := q.entries
  orthogonal := by
    intro i j
    suffices q.entries 0 i * q.entries 0 j + q.entries 1 i * q.entries 1 j +
        q.entries 2 i * q.entries 2 j = if i = j then q.normSq*q.normSq else 0 by
      rw [this, h]
      grind
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp [entries, normSq, three] <;> grind
  det_one := by
    suffices RotationMatrix.det q.entries = q.normSq*q.normSq*q.normSq by
      rw [this, h]
      grind
    simp [RotationMatrix.det, entries, three, normSq]
    grind

/-- m2q_c, Particulars. A non-unit input does not represent any matrix. -/
def Represents (q : SpiceQuaternion R) (m : RotationMatrix R) : Prop :=
  q.normSq = 1 ∧ q.entries = m.entry

variable {p q : SpiceQuaternion R} {a b : RotationMatrix R}

theorem Represents.unit (h : q.Represents a) : q.normSq = 1 := h.1

theorem unique_matrix (h : q.normSq = 1) :
    ∃ a, q.Represents a ∧ ∀ b, q.Represents b → b = a :=
  ⟨q.toMatrix h, ⟨h, rfl⟩, fun _ hb => RotationMatrix.ext hb.2.symm⟩

theorem Represents.neg (h : q.Represents a) : (-q).Represents a := by
  change Represents ⟨-q.scalar, -q.vector1, -q.vector2, -q.vector3⟩ _
  obtain ⟨hu, he⟩ := h
  unfold Represents
  rw [← he]
  constructor
  · simp only [normSq] at *
    grind
  · funext i j
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp [entries, three] <;> grind

theorem Represents.conj (h : q.Represents a) : q.conj.Represents a.transpose := by
  obtain ⟨hu, he⟩ := h
  constructor
  · simp only [normSq, SpiceQuaternion.conj] at *
    grind
  · change _ = flip a.entry
    rw [← he]
    funext i j
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp [entries, SpiceQuaternion.conj, three, flip] <;> grind

theorem Represents.mul (hp : p.Represents a) (hq : q.Represents b) :
    (p.mul q).Represents (a.comp b) := by
  constructor
  · rw [normSq_mul, hp.unit, hq.unit]
    grind
  · rw [entries_mul, hp.2, hq.2]
    rfl

/-- Rotations Required Reading, Definitions. A rotation is identified by
what it does to every vector in the chosen orthonormal basis. -/
def RepresentsRotation (q : SpiceQuaternion R) (f : (Fin 3 → R) → Fin 3 → R) : Prop :=
  ∃ m, q.Represents m ∧ m.act = f

variable {f g : (Fin 3 → R) → Fin 3 → R}

theorem RepresentsRotation.unit (h : q.RepresentsRotation f) : q.normSq = 1 :=
  h.choose_spec.1.unit

theorem unique_rotation (h : q.normSq = 1) :
    ∃ f, q.RepresentsRotation f ∧ ∀ g, q.RepresentsRotation g → g = f := by
  obtain ⟨m, hm, hu⟩ := unique_matrix h
  refine ⟨m.act, ⟨m, hm, rfl⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [hu n hn]

theorem RepresentsRotation.matrix (h : q.RepresentsRotation a.act) : q.Represents a := by
  obtain ⟨m, hm, e⟩ := h
  rwa [← RotationMatrix.act_injective e]

theorem RepresentsRotation.mul (hp : p.RepresentsRotation f) (hq : q.RepresentsRotation g) :
    (p.mul q).RepresentsRotation (f ∘ g) := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  exact ⟨a.comp b, ha.mul hb, funext (a.comp_act b)⟩

end SpiceQuaternion

namespace EngineeringQuaternion

/-- m2q_c, "Relationship between SPICE and Engineering Quaternions":
the list (x,y,z,w) becomes (w,−x,−y,−z). -/
def toSpice (q : EngineeringQuaternion R) : SpiceQuaternion R :=
  ⟨q.scalar, -q.vector1, -q.vector2, -q.vector3⟩

/-- Rotations Required Reading, Definitions: s − v in this style too. -/
def conj (q : EngineeringQuaternion R) : EngineeringQuaternion R :=
  ⟨q.scalar, -q.vector1, -q.vector2, -q.vector3⟩

instance : Neg (EngineeringQuaternion R) where
  neg q := ⟨-q.scalar, -q.vector1, -q.vector2, -q.vector3⟩

/-- Derived from m2q_c conversion and qxq_c multiplication. NAIF does
not specify an engineering product. Keeping operand order forces −v × w. -/
def mul (p q : EngineeringQuaternion R) : EngineeringQuaternion R :=
  ⟨p.scalar*q.scalar - (p.vector1*q.vector1 + p.vector2*q.vector2 + p.vector3*q.vector3),
   p.scalar*q.vector1 + q.scalar*p.vector1 - (p.vector2*q.vector3 - p.vector3*q.vector2),
   p.scalar*q.vector2 + q.scalar*p.vector2 - (p.vector3*q.vector1 - p.vector1*q.vector3),
   p.scalar*q.vector3 + q.scalar*p.vector3 - (p.vector1*q.vector2 - p.vector2*q.vector1)⟩

theorem toSpice_injective {p q : EngineeringQuaternion R} (h : p.toSpice = q.toSpice) :
    p = q := by
  cases p; cases q
  simp only [toSpice, SpiceQuaternion.mk.injEq, mk.injEq] at *
  grind

theorem toSpice_mul (p q : EngineeringQuaternion R) :
    (p.mul q).toSpice = p.toSpice.mul q.toSpice := by
  simp only [toSpice, mul, SpiceQuaternion.mul, SpiceQuaternion.mk.injEq]
  grind

theorem product_iff (p q r : EngineeringQuaternion R) :
    r.toSpice = p.toSpice.mul q.toSpice ↔ r = p.mul q := by
  rw [← toSpice_mul]
  exact ⟨toSpice_injective, congrArg toSpice⟩

theorem toSpice_conj (q : EngineeringQuaternion R) : q.conj.toSpice = q.toSpice.conj := rfl

/-- m2q_c, Particulars: changing the signs of the vector parts preserves length. -/
def normSq (q : EngineeringQuaternion R) : R :=
  q.scalar*q.scalar + q.vector1*q.vector1 + q.vector2*q.vector2 + q.vector3*q.vector3

theorem normSq_toSpice (q : EngineeringQuaternion R) : q.toSpice.normSq = q.normSq := by
  simp only [normSq, toSpice, SpiceQuaternion.normSq]
  grind

/-- m2q_c, "Relationship between SPICE and Engineering Quaternions".
Negating the vector part transposes the matrix of the same four named parts. -/
def toMatrix (q : EngineeringQuaternion R) (h : q.normSq = 1) : RotationMatrix R :=
  (SpiceQuaternion.toMatrix ⟨q.scalar, q.vector1, q.vector2, q.vector3⟩ h).transpose

theorem represents_toMatrix (q : EngineeringQuaternion R) (h : q.normSq = 1) :
    q.toSpice.Represents (q.toMatrix h) := by
  let s : SpiceQuaternion R := ⟨q.scalar, q.vector1, q.vector2, q.vector3⟩
  have hs : s.Represents (s.toMatrix h) := ⟨h, rfl⟩
  exact hs.conj

/-- The derived product composes the engineering matrices in the same order. -/
theorem toMatrix_mul (p q : EngineeringQuaternion R) (hp : p.normSq = 1) (hq : q.normSq = 1) :
    ∃ h : (p.mul q).normSq = 1,
      (p.mul q).toMatrix h = (p.toMatrix hp).comp (q.toMatrix hq) := by
  have hr := (p.represents_toMatrix hp).mul (q.represents_toMatrix hq)
  rw [← toSpice_mul] at hr
  have h := hr.unit
  rw [normSq_toSpice] at h
  exact ⟨h, RotationMatrix.ext (((p.mul q).represents_toMatrix h).2.symm.trans hr.2)⟩

theorem neg_same_matrix (q : EngineeringQuaternion R) (h : q.normSq = 1) :
    ∃ hn : (-q).normSq = 1, (-q).toMatrix hn = q.toMatrix h := by
  have he : (-q).toSpice = -q.toSpice := rfl
  have hr := (q.represents_toMatrix h).neg
  rw [← he] at hr
  have hn := hr.unit
  rw [normSq_toSpice] at hn
  exact ⟨hn, RotationMatrix.ext (((-q).represents_toMatrix hn).2.symm.trans hr.2)⟩

end EngineeringQuaternion
end PropertyKindCalculus
end Interface
