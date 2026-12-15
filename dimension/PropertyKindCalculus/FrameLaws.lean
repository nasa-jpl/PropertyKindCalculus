/-
# FrameLaws — what survives a change of frame, proved once for every commutative ring

`PropertyKindCalculus.Frame` defines readings indexed by frame and the actions of a change of
frame, at any carrier and without Mathlib, and so proves nothing about a sum of products. This
module proves the laws over an arbitrary commutative ring `R`: functoriality, the invariance
of the scalar product under an orthonormal change, the composition and two-sided transpose of
orthonormal changes, additivity, and the witness that a component is not invariant.

`FrameReal` is the specialization at `ℝ`, the specification carrier. The same statements hold
at `ℚ`, `ℤ` or `ℂ` by instantiation. They do not hold at `Float`, which is not a ring: there
a change of frame runs, and agrees with these laws only to rounding.

Two hypotheses tie the quantity layer's carrier vocabulary to the ring: `ScalarCarrier R`
where a scalar product is formed, and `RingCarrier R` where two readings are added.
-/

module

public import PropertyKindCalculus.Frame
public import PropertyKindCalculus.FrameRotation
public import PropertyKindCalculus.QuantityVector
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
-- Private scope only: the proofs below reduce through bodies sealed in the core library.
import all PropertyKindCalculus.Frame
import all PropertyKindCalculus.QuantityVector

@[expose] public section Blanket

namespace PropertyKindCalculus

/-- **The carrier's addition is the ring's.** What lets a law about `InFrame.add`, which adds
through `Carrier`, be proved by ring reasoning. -/
class RingCarrier (R : Type) [Add R] [Carrier R] : Prop where
  add_eq : ∀ a b : R, Carrier.add a b = a + b

namespace FrameLaws

open Finset

variable {R : Type} [CommRing R]
variable {n : Nat} {φ : Type} {f g h : φ} {k k₁ k₂ : KindOfProperty}

/-! ## The bridge to `Finset.sum` -/

/-- **The core recursion is Mathlib's sum.** -/
theorem sumFin_eq_sum : ∀ {m : Nat} (v : Fin m → R), sumFin v = ∑ i, v i := by
  intro m
  induction m with
  | zero => intro v; simp [sumFin]
  | succ p ih => intro v; rw [sumFin, Fin.sum_univ_succ, ih]

/-- The scalar product, as Mathlib writes it. -/
theorem dot_eq_sum [ScalarCarrier R] (hk : ProductKind k₁ k₂ k)
    (x : InFrame f .vector k₁ (Fin n → R)) (y : InFrame f .vector k₂ (Fin n → R)) :
    (InFrame.dot hk x y).components = ∑ i, x.components i * y.components i := by
  rw [InFrame.dot_components, sumFin_eq_sum]

/-- The matrix action, as Mathlib writes it. -/
theorem mulVec_eq_sum (c : FrameChange n R f g) (v : Fin n → R) (i : Fin n) :
    c.mulVec v i = ∑ j, c.entry i j * v j := by
  rw [FrameChange.mulVec, sumFin_eq_sum]

/-- Orthonormality, as Mathlib writes it. -/
theorem isOrthonormal_iff (c : FrameChange n R f g) :
    c.IsOrthonormal
      ↔ ∀ i j : Fin n, (∑ m, c.entry m i * c.entry m j) = if i = j then 1 else 0 := by
  constructor
  · intro hc i j; rw [← sumFin_eq_sum]; exact hc i j
  · intro hc i j; rw [sumFin_eq_sum]; exact hc i j

/-! ## Functoriality -/

/-- **Staying put changes nothing**: the identity change acts as the identity on components. -/
theorem mulVec_id (v : Fin n → R) (i : Fin n) :
    (FrameChange.id n R f).mulVec v i = v i := by
  rw [mulVec_eq_sum]
  simp [FrameChange.id]

/-- **Two changes compose**: `f → g` then `g → h` is `f → h` by the composite. -/
theorem mulVec_comp (c₂ : FrameChange n R g h) (c₁ : FrameChange n R f g) (v : Fin n → R) :
    (c₂.comp c₁).mulVec v = c₂.mulVec (c₁.mulVec v) := by
  funext i
  have hL : (c₂.comp c₁).mulVec v i = ∑ j, (∑ m, c₂.entry i m * c₁.entry m j) * v j := by
    rw [mulVec_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [FrameChange.comp, sumFin_eq_sum]
  have hR : c₂.mulVec (c₁.mulVec v) i = ∑ m, c₂.entry i m * (∑ j, c₁.entry m j * v j) := by
    rw [mulVec_eq_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [mulVec_eq_sum]
  rw [hL, hR]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

/-! ## The invariance result -/

/-- **The scalar product is invariant under an orthonormal matrix**: `(C v) · (C w) = v · w`,
because orthonormality collapses `Σᵢ C i j · C i l` to `δⱼₗ`. -/
theorem sum_mulVec_mul_mulVec {c : FrameChange n R f g} (hc : c.IsOrthonormal)
    (v w : Fin n → R) : ∑ i, c.mulVec v i * c.mulVec w i = ∑ i, v i * w i := by
  calc ∑ i, c.mulVec v i * c.mulVec w i
      = ∑ i, ∑ j, ∑ l, c.entry i j * c.entry i l * (v j * w l) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec_eq_sum, mulVec_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ j, ∑ l, (∑ i, c.entry i j * c.entry i l) * (v j * w l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
    _ = ∑ j, v j * w j := by
        have hcj : ∀ j l : Fin n,
            (∑ i, c.entry i j * c.entry i l) = if j = l then 1 else 0 :=
          fun j l => (isOrthonormal_iff c).mp hc j l
        simp only [hcj, ite_mul, one_mul, zero_mul]
        simp

/-! ## Orthonormal changes compose and have their transpose as two-sided inverse -/

/-- **Orthonormal changes compose to an orthonormal change.** -/
theorem isOrthonormal_comp {c₂ : FrameChange n R g h} {c₁ : FrameChange n R f g}
    (h₂ : c₂.IsOrthonormal) (h₁ : c₁.IsOrthonormal) : (c₂.comp c₁).IsOrthonormal := by
  rw [isOrthonormal_iff] at h₁ h₂ ⊢
  intro i j
  calc ∑ m, (c₂.comp c₁).entry m i * (c₂.comp c₁).entry m j
      = ∑ m, ∑ a, ∑ b, c₂.entry m a * c₂.entry m b * (c₁.entry a i * c₁.entry b j) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [FrameChange.comp, sumFin_eq_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a, ∑ b, (∑ m, c₂.entry m a * c₂.entry m b) *
          (c₁.entry a i * c₁.entry b j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
    _ = ∑ a, c₁.entry a i * c₁.entry a j := by
        simp only [h₂, ite_mul, one_mul, zero_mul]
        simp
    _ = if i = j then 1 else 0 := h₁ i j

/-- **The transpose of an orthonormal change undoes it**, on components: `Cᵀ C = I`, which is
the hypothesis itself. -/
theorem mulVec_transpose_mulVec {c : FrameChange n R f g} (hc : c.IsOrthonormal)
    (v : Fin n → R) : c.transpose.mulVec (c.mulVec v) = v := by
  rw [← mulVec_comp]
  funext i
  have hid : ∀ j, (c.transpose.comp c).entry i j = if i = j then 1 else 0 := fun j => by
    simp only [FrameChange.comp, FrameChange.transpose]
    exact hc i j
  rw [mulVec_eq_sum]
  simp [hid]

/-- **The transpose of an orthonormal change is orthonormal**: `Cᵀ C = I` gives `C Cᵀ = I`, since
a one-sided inverse of a square matrix over a commutative ring is two-sided; no field is needed. -/
theorem isOrthonormal_transpose {c : FrameChange n R f g}
    (hc : c.IsOrthonormal) : c.transpose.IsOrthonormal := by
  rw [isOrthonormal_iff] at hc ⊢
  have hleft : (Matrix.of c.entry).transpose * Matrix.of c.entry = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hc i j
  have hright := mul_eq_one_comm.mp hleft
  intro i j
  have hij := congrFun (congrFun hright i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at hij
  exact hij

/-- **An orthonormal change undoes its transpose**, on components: the other order, `C Cᵀ`. -/
theorem mulVec_mulVec_transpose {c : FrameChange n R f g} (hc : c.IsOrthonormal)
    (w : Fin n → R) : c.mulVec (c.transpose.mulVec w) = w :=
  mulVec_transpose_mulVec (isOrthonormal_transpose hc) w

/-! ## The elementary turns are orthonormal -/

/-- **A turn about the third axis is orthonormal**, given only `c * c + s * s = 1`. -/
theorem aboutThird_isOrthonormal (f g : φ) {c s : R} (hcs : c * c + s * s = 1) :
    (FrameChange.aboutThird f g c s).IsOrthonormal := by
  rw [isOrthonormal_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [FrameChange.aboutThird, Fin.sum_univ_succ] <;>
    first | exact hcs | (rw [add_comm]; exact hcs) | ring

/-- **A turn about the first axis is orthonormal**, given only `c * c + s * s = 1`. -/
theorem aboutFirst_isOrthonormal (f g : φ) {c s : R} (hcs : c * c + s * s = 1) :
    (FrameChange.aboutFirst f g c s).IsOrthonormal := by
  rw [isOrthonormal_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [FrameChange.aboutFirst, Fin.sum_univ_succ] <;>
    first | exact hcs | (rw [add_comm]; exact hcs) | ring

/-- **The three turns composed are orthonormal**, given the unit-circle fact for each angle. -/
theorem thirdFirstThird_isOrthonormal (f a b g : φ) {cΩ sΩ ci si cω sω : R}
    (hΩ : cΩ * cΩ + sΩ * sΩ = 1) (hi : ci * ci + si * si = 1) (hω : cω * cω + sω * sω = 1) :
    (FrameChange.thirdFirstThird f a b g cΩ sΩ ci si cω sω).IsOrthonormal :=
  isOrthonormal_comp (aboutThird_isOrthonormal b g hΩ)
    (isOrthonormal_comp (aboutFirst_isOrthonormal a b hi) (aboutThird_isOrthonormal f a hω))

/-! ## Every change is additive -/

/-- **A change of frame is additive on components.** No orthonormality is needed. -/
theorem mulVec_add (c : FrameChange n R f g) (v w : Fin n → R) :
    c.mulVec (v + w) = c.mulVec v + c.mulVec w := by
  funext i
  simp only [Pi.add_apply, mulVec_eq_sum, mul_add, Finset.sum_add_distrib]

/-- A change of frame sends the zero vector to the zero vector. -/
theorem mulVec_zero (c : FrameChange n R f g) : c.mulVec 0 = 0 := by
  funext i
  simp [mulVec_eq_sum]

/-- Which coordinates must survive a projection? A reader of the retained coordinates
can recover component `j` of the changed vector for every input exactly when row `j`
vanishes outside them. A missing entry is detected by the corresponding basis vector. -/
theorem component_recovery_iff (c : FrameChange n R f g) (j : Fin n) (keep : Finset (Fin n)) :
    (∃ read : (↥keep → R) → R, ∀ v : Fin n → R,
      read (fun i => v i.val) = c.mulVec v j) ↔
    ∀ i ∉ keep, c.entry j i = 0 := by
  constructor
  · rintro ⟨read, h⟩ i hi
    have same : (fun k : ↥keep => (Pi.single i 1 : Fin n → R) k.val) =
        (fun _ : ↥keep => (0 : R)) := by
      funext k
      have hki : k.val ≠ i := fun e => hi (e ▸ k.property)
      simp [hki]
    have eq := h (Pi.single i 1)
    rw [same] at eq
    have zero := h 0
    rw [mulVec_zero] at zero
    simpa [mulVec_eq_sum, Pi.single_apply] using eq.symm.trans zero
  · intro h
    refine ⟨fun x => c.mulVec (fun i => if hi : i ∈ keep then x ⟨i, hi⟩ else 0) j, ?_⟩
    intro v
    simp only [mulVec_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ keep
    · simp [hi]
    · simp [h i hi]

/-- **Two matrices that act alike are one matrix.** -/
theorem eq_of_mulVec_eq {A B : FrameChange n R f g}
    (h : ∀ v : Fin n → R, A.mulVec v = B.mulVec v) : A = B := by
  cases A with | mk a => cases B with | mk b =>
  congr 1
  funext i j
  have hij := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_eq_sum, Pi.single_apply] using hij

/-- **Pooling loses which worker read what, unless the workers agree.** The reference
resultant `A x + B y` of two shards is a function of their pooled sum `x + y`, for every pair
of readings, exactly when the two changes are the same. The recovery need not be linear. -/
theorem pooled_recovery_iff (A B : FrameChange n R f g) :
    (∃ r : (Fin n → R) → (Fin n → R), ∀ x y : Fin n → R, r (x + y) = A.mulVec x + B.mulVec y)
      ↔ A = B := by
  constructor
  · rintro ⟨r, hr⟩
    refine eq_of_mulVec_eq fun v => ?_
    have hA := hr v 0
    have hB := hr 0 v
    rw [add_zero, mulVec_zero, add_zero] at hA
    rw [zero_add, mulVec_zero, zero_add] at hB
    rw [← hA, ← hB]
  · rintro rfl
    exact ⟨A.mulVec, fun x y => mulVec_add A x y⟩

/-! ## A kernel's changes are coherent

Matrix algebra is done through Mathlib's `Matrix`; `mat` is the bridge. -/

/-- The matrix of a change of frame, as Mathlib writes it. -/
def mat (c : FrameChange n R f g) : Matrix (Fin n) (Fin n) R := Matrix.of c.entry

omit [CommRing R] in
theorem mat_injective {c d : FrameChange n R f g} (h : mat c = mat d) : c = d := by
  cases c with | mk a => cases d with | mk b =>
  have hab : a = b := by
    funext i j
    exact congrFun (congrFun h i) j
  rw [hab]

theorem mat_comp (c₂ : FrameChange n R g h) (c₁ : FrameChange n R f g) :
    mat (c₂.comp c₁) = mat c₂ * mat c₁ := by
  ext i j
  simp only [mat, FrameChange.comp, sumFin_eq_sum, Matrix.of_apply, Matrix.mul_apply]

omit [CommRing R] in
theorem mat_transpose (c : FrameChange n R f g) : mat c.transpose = (mat c).transpose := by rfl

theorem mat_id (f : φ) : mat (FrameChange.id n R f) = 1 := by
  ext i j
  simp only [mat, FrameChange.id, Matrix.of_apply, Matrix.one_apply]

omit [CommRing R] in
theorem mat_retag {ψ : Type} (f' g' : ψ) (c : FrameChange n R f g) :
    mat (c.retag f' g') = mat c := by rfl

/-- Orthonormality, as a matrix equation: `Cᵀ C = 1`. -/
theorem isOrthonormal_iff_mat (c : FrameChange n R f g) :
    c.IsOrthonormal ↔ (mat c).transpose * mat c = 1 := by
  rw [isOrthonormal_iff]
  constructor
  · intro hc; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact hc i j
  · intro hc i j
    have hij := congrFun (congrFun hc i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hij
    exact hij

/-- The identity change is orthonormal. -/
theorem isOrthonormal_id (f : φ) : (FrameChange.id n R f).IsOrthonormal := by
  rw [isOrthonormal_iff_mat, mat_id, Matrix.transpose_one, one_mul]

section Kernel

variable {K : FrameKernel φ n R}

/-- The change from any frame of an orthonormal kernel to the inertial basis is orthonormal. -/
theorem toInertialWithin_isOrthonormal (hK : K.IsOrthonormal) :
    ∀ (d : Nat) (f : φ), (K.toInertialWithin d f).IsOrthonormal := by
  intro d
  induction d with
  | zero => intro f; exact isOrthonormal_id (FrameAnchor.frame f)
  | succ d ih =>
    intro f
    have hf := hK f
    rw [FrameKernel.toInertialWithin, FrameKernel.follow]
    cases hdef : K.definition f with
    | inertial => exact isOrthonormal_id (FrameAnchor.frame f)
    | fixedOffset relative toRelative =>
      simp only [hdef] at hf
      exact isOrthonormal_comp (ih relative) hf

/-- `Tᵀ T = 1` for the change `T` from a frame to the inertial basis. -/
theorem toInertial_transpose_mul (hK : K.IsOrthonormal) (f : φ) :
    (mat (K.toInertial f)).transpose * mat (K.toInertial f) = 1 :=
  (isOrthonormal_iff_mat _).mp (toInertialWithin_isOrthonormal hK K.depth f)

/-- `T Tᵀ = 1`, the other order. -/
theorem toInertial_mul_transpose (hK : K.IsOrthonormal) (f : φ) :
    mat (K.toInertial f) * (mat (K.toInertial f)).transpose = 1 :=
  mul_eq_one_comm.mp (toInertial_transpose_mul hK f)

/-- The matrix of a kernel's change: to the inertial basis from `f`, and back to `g`. -/
theorem mat_change (f g : K.Frame) :
    mat (K.change f g) = (mat (K.toInertial g.id)).transpose * mat (K.toInertial f.id) := by
  rw [FrameKernel.change, mat_retag, mat_comp, mat_transpose]

/-- **Every change of an orthonormal kernel is orthonormal.** -/
theorem change_isOrthonormal (hK : K.IsOrthonormal) (f g : K.Frame) :
    (K.change f g).IsOrthonormal := by
  rw [isOrthonormal_iff_mat, mat_change, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (mat (K.toInertial g.id)),
    toInertial_mul_transpose hK, one_mul, toInertial_transpose_mul hK]

/-- **Staying put is the identity change.** -/
theorem change_self (hK : K.IsOrthonormal) (f : K.Frame) :
    K.change f f = FrameChange.id n R f := by
  apply mat_injective
  rw [mat_change, mat_id, toInertial_transpose_mul hK]

/-- **Every path between two frames is the same change**: `f → g → h` is `f → h`. -/
theorem change_comp (hK : K.IsOrthonormal) (f g h : K.Frame) :
    (K.change g h).comp (K.change f g) = K.change f h := by
  apply mat_injective
  rw [mat_comp, mat_change, mat_change, mat_change, Matrix.mul_assoc,
    ← Matrix.mul_assoc (mat (K.toInertial g.id)), toInertial_mul_transpose hK, one_mul]

/-- **The way back is the transpose.** -/
theorem change_transpose (f g : K.Frame) : (K.change f g).transpose = K.change g f := by
  apply mat_injective
  rw [mat_transpose, mat_change, mat_change, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **A grounded kernel's change along a definition is the defined matrix.** -/
theorem change_fixedOffset (hK : K.IsOrthonormal) (hg : K.Grounded) {f relative : φ}
    {toRelative : FrameChange n R f relative}
    (hf : K.definition f = .fixedOffset relative toRelative) :
    K.change ⟨f⟩ ⟨relative⟩ = toRelative.retag _ _ := by
  apply mat_injective
  rw [mat_change, mat_retag]
  show (mat (K.toInertial relative)).transpose * mat (K.toInertial f) = mat toRelative
  rw [K.toInertial_fixedOffset hg hf, mat_comp, mat_retag, ← Matrix.mul_assoc,
    toInertial_transpose_mul hK, one_mul]

/-- **And against a definition, its transpose.** -/
theorem change_to_fixedOffset (hK : K.IsOrthonormal) (hg : K.Grounded) {f relative : φ}
    {toRelative : FrameChange n R f relative}
    (hf : K.definition f = .fixedOffset relative toRelative) :
    K.change ⟨relative⟩ ⟨f⟩ = toRelative.transpose.retag _ _ := by
  rw [← change_transpose, change_fixedOffset hK hg hf]
  rfl

/-! ## Readings under a kernel's changes -/

/-- **Reading in the same frame changes nothing.** -/
theorem toFrameVector_self (hK : K.IsOrthonormal) {f : K.Frame}
    (x : InFrame f .vector k (Fin n → R)) : InFrame.toFrameVector f x = x := by
  cases x with | mk q => cases q with | mk m =>
  simp only [InFrame.toFrameVector, InFrame.components, InFrame.mk.injEq, Quantity.mk.injEq]
  rw [change_self hK]
  funext i
  exact mulVec_id m i

/-- **The route does not matter**: read in `g` and then in `h`, or in `h` at once. -/
theorem toFrameVector_comp (hK : K.IsOrthonormal) {f : K.Frame} (g h : K.Frame)
    (x : InFrame f .vector k (Fin n → R)) :
    InFrame.toFrameVector h (InFrame.toFrameVector g x) = InFrame.toFrameVector h x := by
  cases x with | mk q => cases q with | mk m =>
  simp only [InFrame.toFrameVector, InFrame.components, InFrame.mk.injEq, Quantity.mk.injEq]
  rw [← mulVec_comp, change_comp hK]

/-- **There and back**: read in `g` and then in `f` again, the reading is unchanged. -/
theorem toFrameVector_roundTrip (hK : K.IsOrthonormal) {f : K.Frame} (g : K.Frame)
    (x : InFrame f .vector k (Fin n → R)) :
    InFrame.toFrameVector f (InFrame.toFrameVector g x) = x := by
  rw [toFrameVector_comp hK, toFrameVector_self hK]

/-- **The scalar product is the same in every frame of an orthonormal kernel.** -/
theorem dot_toFrameVector [ScalarCarrier R] (hK : K.IsOrthonormal) {f : K.Frame} (g : K.Frame)
    (hk : ProductKind k₁ k₂ k)
    (x : InFrame f .vector k₁ (Fin n → R)) (y : InFrame f .vector k₂ (Fin n → R)) :
    (InFrame.dot hk (InFrame.toFrameVector g x) (InFrame.toFrameVector g y)).components
      = (InFrame.dot hk x y).components := by
  rw [dot_eq_sum, dot_eq_sum]
  simp only [InFrame.toFrameVector_components]
  exact sum_mulVec_mul_mulVec (change_isOrthonormal hK f g) _ _

/-- **The squared magnitude is the same in every frame**: the diagonal case. -/
theorem normSq_toFrameVector [ScalarCarrier R] (hK : K.IsOrthonormal) {f : K.Frame}
    (g : K.Frame) (hk : ProductKind k₁ k₁ k) (x : InFrame f .vector k₁ (Fin n → R)) :
    (InFrame.normSq hk (InFrame.toFrameVector g x)).components
      = (InFrame.normSq hk x).components :=
  dot_toFrameVector hK g hk x x

/-- **Reading in another frame commutes with the sum of two readings.** Readings add by
`Carrier.add` and `mulVec_add` is about the ring's `+`; `RingCarrier` is the bridge. -/
theorem toFrameVector_add [Carrier R] [RingCarrier R] (hk : DifferenceKind k) {f : K.Frame}
    (g : K.Frame) (x y : InFrame f .vector k (Fin n → R)) :
    InFrame.toFrameVector g (x.add hk y)
      = (InFrame.toFrameVector g x).add hk (InFrame.toFrameVector g y) := by
  cases x with | mk p => cases p with | mk v =>
  cases y with | mk q => cases q with | mk w =>
  have hadd : ∀ a b : Fin n → R, Carrier.add a b = a + b := fun a b =>
    funext fun i => RingCarrier.add_eq (a i) (b i)
  simp only [InFrame.toFrameVector, InFrame.add, InFrame.components, Quantity.add,
    InFrame.mk.injEq, Quantity.mk.injEq, hadd]
  exact mulVec_add _ v w

end Kernel

/-! ## What is not invariant -/

/-- The quarter-turn of the plane, `[[0, −1], [1, 0]]`. -/
def quarterTurn (R : Type) [CommRing R] (f g : φ) : FrameChange 2 R f g :=
  ⟨fun i j => if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)⟩

/-- The quarter-turn is orthonormal. -/
theorem quarterTurn_isOrthonormal (f g : φ) : (quarterTurn R f g).IsOrthonormal := by
  rw [isOrthonormal_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarterTurn, Fin.sum_univ_succ]

/-- The two frames of the smallest kernel with a change that is not the identity. -/
inductive QuarterTurnFrame where
  /-- The inertial frame. -/
  | base
  /-- The frame a quarter turn from it. -/
  | turned
deriving DecidableEq, Repr

/-- The kernel of a plane frame and the frame a quarter turn from it. -/
def quarterTurnKernel (R : Type) [CommRing R] : FrameKernel QuarterTurnFrame 2 R where
  definition
    | .base => .inertial
    | .turned => .fixedOffset .base (quarterTurn R QuarterTurnFrame.base QuarterTurnFrame.turned).transpose
  depth := 1

/-- Its inertial frame. -/
def quarterTurnBase (R : Type) [CommRing R] : (quarterTurnKernel R).Frame := ⟨.base⟩

/-- Its turned frame. -/
def quarterTurned (R : Type) [CommRing R] : (quarterTurnKernel R).Frame := ⟨.turned⟩

theorem quarterTurnKernel_grounded : (quarterTurnKernel R).Grounded := by
  intro f; cases f <;> simp [quarterTurnKernel, FrameKernel.GroundedWithin]

theorem quarterTurnKernel_isOrthonormal : (quarterTurnKernel R).IsOrthonormal := by
  intro f
  cases f
  · simp [quarterTurnKernel]
  · exact isOrthonormal_transpose
      (quarterTurn_isOrthonormal QuarterTurnFrame.base QuarterTurnFrame.turned)

/-- The kernel's change from its base to its turned frame is the quarter-turn. -/
theorem quarterTurnKernel_change :
    (quarterTurnKernel R).change (quarterTurnBase R) (quarterTurned R)
      = quarterTurn R (quarterTurnBase R) (quarterTurned R) :=
  change_to_fixedOffset (K := quarterTurnKernel R) (f := .turned) (relative := .base)
    quarterTurnKernel_isOrthonormal quarterTurnKernel_grounded rfl

/-- **A component is not invariant**: `(1, 0)` has first component `1` in the base frame and
`0` in the quarter-turned frame, wherever `0 ≠ 1`. -/
theorem component_not_invariant [Nontrivial R] (k : KindOfProperty) :
    ∃ x : InFrame (quarterTurnBase R) .vector k (Fin 2 → R),
      (InFrame.toFrameVector (quarterTurned R) x).components 0 ≠ x.components 0 := by
  refine ⟨⟨⟨fun i => if i = 0 then 1 else 0⟩⟩, ?_⟩
  have hl : (InFrame.toFrameVector (quarterTurned R)
        (⟨⟨fun i => if i = 0 then 1 else 0⟩⟩ :
          InFrame (quarterTurnBase R) .vector k (Fin 2 → R))).components 0 = (0 : R) := by
    rw [InFrame.toFrameVector_components, quarterTurnKernel_change, mulVec_eq_sum]
    simp [quarterTurn, InFrame.components]
  rw [hl]
  simp [InFrame.components]

end FrameLaws

end PropertyKindCalculus

end Blanket
