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
variable {n : Nat} {f g h : Frame} {k k₁ k₂ : KindOfProperty}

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

/-- The identity change of frame is the identity on readings. -/
theorem toFrameVector_id (x : InFrame f .vector k (Fin n → R)) :
    InFrame.toFrameVector (FrameChange.id n R f) x = x := by
  cases x with | mk q => cases q with | mk m =>
  simp only [InFrame.toFrameVector, InFrame.components, InFrame.mk.injEq, Quantity.mk.injEq]
  funext i
  exact mulVec_id m i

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

/-- Composition, on readings. -/
theorem toFrameVector_comp (c₂ : FrameChange n R g h) (c₁ : FrameChange n R f g)
    (x : InFrame f .vector k (Fin n → R)) :
    InFrame.toFrameVector (c₂.comp c₁) x
      = InFrame.toFrameVector c₂ (InFrame.toFrameVector c₁ x) := by
  cases x with | mk q => cases q with | mk m =>
  simp only [InFrame.toFrameVector, InFrame.components, InFrame.mk.injEq, Quantity.mk.injEq]
  exact mulVec_comp c₂ c₁ m

/-! ## The invariance result -/

/-- **The scalar product is invariant under an orthonormal change of frame**:
`(C x) · (C y) = x · y`, because orthonormality collapses `Σᵢ C i j · C i l` to `δⱼₗ`. -/
theorem dot_toFrameVector [ScalarCarrier R] {c : FrameChange n R f g} (hc : c.IsOrthonormal)
    (hk : ProductKind k₁ k₂ k)
    (x : InFrame f .vector k₁ (Fin n → R)) (y : InFrame f .vector k₂ (Fin n → R)) :
    (InFrame.dot hk (InFrame.toFrameVector c x) (InFrame.toFrameVector c y)).components
      = (InFrame.dot hk x y).components := by
  rw [dot_eq_sum, dot_eq_sum]
  simp only [InFrame.toFrameVector_components]
  calc ∑ i, c.mulVec x.components i * c.mulVec y.components i
      = ∑ i, ∑ j, ∑ l, c.entry i j * c.entry i l * (x.components j * y.components l) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec_eq_sum, mulVec_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ j, ∑ l, (∑ i, c.entry i j * c.entry i l) * (x.components j * y.components l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
    _ = ∑ j, x.components j * y.components j := by
        have hcj : ∀ j l : Fin n,
            (∑ i, c.entry i j * c.entry i l) = if j = l then 1 else 0 :=
          fun j l => (isOrthonormal_iff c).mp hc j l
        simp only [hcj, ite_mul, one_mul, zero_mul]
        simp

/-- **The squared magnitude is invariant**: the diagonal case. -/
theorem normSq_toFrameVector [ScalarCarrier R] {c : FrameChange n R f g}
    (hc : c.IsOrthonormal) (hk : ProductKind k₁ k₁ k) (x : InFrame f .vector k₁ (Fin n → R)) :
    (InFrame.normSq hk (InFrame.toFrameVector c x)).components
      = (InFrame.normSq hk x).components :=
  dot_toFrameVector hc hk x x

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

/-- **There and back**: an orthonormal change and then its transpose return the reading. -/
theorem toFrameVector_transpose {c : FrameChange n R f g} (hc : c.IsOrthonormal)
    (x : InFrame f .vector k (Fin n → R)) :
    InFrame.toFrameVector c.transpose (InFrame.toFrameVector c x) = x := by
  cases x with | mk q => cases q with | mk m =>
  simp only [InFrame.toFrameVector, InFrame.components, InFrame.mk.injEq, Quantity.mk.injEq]
  exact mulVec_transpose_mulVec hc m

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

/-- **Back and there**: the transpose of an orthonormal change and then the change return
the reading. -/
theorem toFrameVector_of_transpose {c : FrameChange n R f g} (hc : c.IsOrthonormal)
    (y : InFrame g .vector k (Fin n → R)) :
    InFrame.toFrameVector c (InFrame.toFrameVector c.transpose y) = y :=
  toFrameVector_transpose (isOrthonormal_transpose hc) y

/-! ## The elementary turns are orthonormal -/

/-- **A turn about the third axis is orthonormal**, given only `c * c + s * s = 1`. -/
theorem aboutThird_isOrthonormal (f g : Frame) {c s : R} (hcs : c * c + s * s = 1) :
    (FrameChange.aboutThird f g c s).IsOrthonormal := by
  rw [isOrthonormal_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [FrameChange.aboutThird, Fin.sum_univ_succ] <;>
    first | exact hcs | (rw [add_comm]; exact hcs) | ring

/-- **A turn about the first axis is orthonormal**, given only `c * c + s * s = 1`. -/
theorem aboutFirst_isOrthonormal (f g : Frame) {c s : R} (hcs : c * c + s * s = 1) :
    (FrameChange.aboutFirst f g c s).IsOrthonormal := by
  rw [isOrthonormal_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [FrameChange.aboutFirst, Fin.sum_univ_succ] <;>
    first | exact hcs | (rw [add_comm]; exact hcs) | ring

/-- **The three turns composed are orthonormal**, given the unit-circle fact for each angle. -/
theorem thirdFirstThird_isOrthonormal (f a b g : Frame) {cΩ sΩ ci si cω sω : R}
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

/-- **A change of frame commutes with the sum of two readings.** Readings add by `Carrier.add`
and `mulVec_add` is about the ring's `+`; `RingCarrier` is the bridge, used componentwise. -/
theorem toFrameVector_add [Carrier R] [RingCarrier R] (hk : DifferenceKind k)
    (c : FrameChange n R f g) (x y : InFrame f .vector k (Fin n → R)) :
    InFrame.toFrameVector c (x.add hk y)
      = (InFrame.toFrameVector c x).add hk (InFrame.toFrameVector c y) := by
  cases x with | mk p => cases p with | mk v =>
  cases y with | mk q => cases q with | mk w =>
  have hadd : ∀ a b : Fin n → R, Carrier.add a b = a + b := fun a b =>
    funext fun i => RingCarrier.add_eq (a i) (b i)
  simp only [InFrame.toFrameVector, InFrame.add, InFrame.components, Quantity.add,
    InFrame.mk.injEq, Quantity.mk.injEq, hadd]
  exact mulVec_add c v w

/-! ## What is not invariant -/

/-- The quarter-turn of the plane, `[[0, −1], [1, 0]]`. -/
def quarterTurn (R : Type) [CommRing R] (f g : Frame) : FrameChange 2 R f g :=
  ⟨fun i j => if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)⟩

/-- The quarter-turn is orthonormal. -/
theorem quarterTurn_isOrthonormal (f g : Frame) : (quarterTurn R f g).IsOrthonormal := by
  rw [isOrthonormal_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarterTurn, Fin.sum_univ_succ]

/-- **A component is not invariant**: `(1, 0)` has first component `1` in `f` and `0` in the
quarter-turned frame, wherever `0 ≠ 1`. -/
theorem component_not_invariant [Nontrivial R] (f g : Frame) (k : KindOfProperty) :
    ∃ x : InFrame f .vector k (Fin 2 → R),
      (InFrame.toFrameVector (quarterTurn R f g) x).components 0 ≠ x.components 0 := by
  refine ⟨⟨⟨fun i => if i = 0 then 1 else 0⟩⟩, ?_⟩
  have hl : (InFrame.toFrameVector (quarterTurn R f g)
        (⟨⟨fun i => if i = 0 then 1 else 0⟩⟩ : InFrame f .vector k (Fin 2 → R))).components 0
      = (0 : R) := by
    rw [InFrame.toFrameVector_components, mulVec_eq_sum]
    simp [quarterTurn, InFrame.components]
  rw [hl]
  simp [InFrame.components]

end FrameLaws

end PropertyKindCalculus

end Blanket
