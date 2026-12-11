/-
# FrameReal — what survives a change of frame, proved at the specification carrier

`PropertyKindCalculus.Frame` defines the structure: readings indexed by frame, the three
variances, and the actions that implement their transformation laws. It proves nothing,
because a statement about a sum of products needs ring laws and the Mathlib-free core does
not carry them. This module supplies them at `ℝ`, exactly as `QuantityReal` supplies the
specification carrier for `Quantity`.

Three results, and they are the requirement rather than a convenience:

  * **functoriality** — the identity change acts as the identity, and composing two changes
    is the composite change (`toFrameVector_id`, `toFrameVector_comp`). Without these,
    "changing the frame" would not be an action of anything and "changing it back" would not
    be a meaningful phrase. They are the frame twin of `UnitConversion.convertReal_self` and
    `convertReal_roundtrip`.
  * **invariance of the scalar product** (`dot_toFrameVector`) — the payoff. Two vector
    quantities contracted in one frame give the same number as their images contracted in
    any orthonormally related frame. Everything scalar that a physical model computes from
    vector quantities — a kinetic energy, a potential energy, a modulus, a work — is a
    scalar product, so this single theorem is what "a change of representation does not
    change the physics" amounts to in this setting.
  * **non-invariance of a component** — stated as its own theorem with a witness
    (`component_not_invariant`), because the preceding results are precisely the kind a
    reader over-generalizes. A component is not a scalar; it is a number that happens to
    have no free index left.

The hypothesis throughout is `IsOrthonormal`, never a field of `FrameChange` — a general
linear change of frame is a perfectly good thing to apply, and it does not preserve the dot
product. Making orthonormality a hypothesis is what lets the type say the first and the
theorem say the second.

Every proof is in `FrameLaws`, stated once for a commutative ring; each theorem here is that
law at `ℝ`, under the name the rest of the library uses.
-/

module

public import PropertyKindCalculus.Frame
public import PropertyKindCalculus.FrameLaws
public import PropertyKindCalculus.QuantityReal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
-- Private scope only: the checks below reduce through bodies sealed in the core
-- library; `import all` gives this file the reduction without exposing them.
import all PropertyKindCalculus.Frame
import all PropertyKindCalculus.Bounds

@[expose] public section Blanket

namespace PropertyKindCalculus

open Finset

variable {n : Nat} {f g h : Frame} {k k₁ k₂ : KindOfProperty}

/-- `ℝ`'s carrier addition is its ring addition, so the generic additivity law applies. -/
instance : RingCarrier ℝ := ⟨fun _ _ => rfl⟩

/-! ## The bridge to `Finset.sum`

The core's `sumFin` is a plain recursion — no `Fintype`, so that a change of frame runs at
`Float`. Over `ℝ` it is Mathlib's sum, and every proof in `FrameLaws` is conducted through this one
rewrite. -/

/-- **The core recursion is Mathlib's sum.** -/
theorem sumFin_eq_sum : ∀ {m : Nat} (v : Fin m → ℝ), sumFin v = ∑ i, v i :=
  @FrameLaws.sumFin_eq_sum ℝ _

/-- The scalar product, as Mathlib writes it. -/
theorem dot_eq_sum (hk : ProductKind k₁ k₂ k)
    (x : InFrame f .vector k₁ (Fin n → ℝ)) (y : InFrame f .vector k₂ (Fin n → ℝ)) :
    (InFrame.dot hk x y).components = ∑ i, x.components i * y.components i :=
  FrameLaws.dot_eq_sum hk x y

/-- The matrix action, as Mathlib writes it. -/
theorem mulVec_eq_sum (c : FrameChange n ℝ f g) (v : Fin n → ℝ) (i : Fin n) :
    c.mulVec v i = ∑ j, c.entry i j * v j :=
  FrameLaws.mulVec_eq_sum c v i

/-- Orthonormality, as Mathlib writes it. -/
theorem isOrthonormal_iff (c : FrameChange n ℝ f g) :
    c.IsOrthonormal
      ↔ ∀ i j : Fin n, (∑ m, c.entry m i * c.entry m j) = if i = j then 1 else 0 :=
  FrameLaws.isOrthonormal_iff c

/-! ## Functoriality — a change of frame is an action -/

/-- **Staying put changes nothing.** The identity frame change acts as the identity on
components. -/
@[simp] theorem mulVec_id (v : Fin n → ℝ) (i : Fin n) :
    (FrameChange.id n ℝ f).mulVec v i = v i :=
  FrameLaws.mulVec_id v i

/-- The identity change of frame is the identity on readings. -/
@[simp] theorem toFrameVector_id (x : InFrame f .vector k (Fin n → ℝ)) :
    InFrame.toFrameVector (FrameChange.id n ℝ f) x = x :=
  FrameLaws.toFrameVector_id x

/-- **Two changes compose.** Going `f → g` and then `g → h` is going `f → h` by the
composite — so a frame change can be undone, and a chain of them is a single one. -/
theorem mulVec_comp (c₂ : FrameChange n ℝ g h) (c₁ : FrameChange n ℝ f g) (v : Fin n → ℝ) :
    (c₂.comp c₁).mulVec v = c₂.mulVec (c₁.mulVec v) :=
  FrameLaws.mulVec_comp c₂ c₁ v

/-- Composition, on readings. -/
theorem toFrameVector_comp (c₂ : FrameChange n ℝ g h) (c₁ : FrameChange n ℝ f g)
    (x : InFrame f .vector k (Fin n → ℝ)) :
    InFrame.toFrameVector (c₂.comp c₁) x
      = InFrame.toFrameVector c₂ (InFrame.toFrameVector c₁ x) :=
  FrameLaws.toFrameVector_comp c₂ c₁ x

/-! ## The invariance result -/

/-- **The scalar product is invariant under an orthonormal change of frame.**

`(C x) · (C y) = x · y`. Expanding both matrix actions and exchanging the order of
summation collects the frame's entries into `Σᵢ C i j · C i l`, which orthonormality
collapses to `δⱼₗ` — so the frame leaves the expression entirely and what remains is the
contraction in the original frame.

This is the theorem the whole module is for. Every scalar a mechanical model reads off a
configuration is a contraction of vector quantities — kinetic energy `½ m (v·v)`, potential
energy, work `F·d`, a modulus — so *this* is the sense in which choosing Cartesian
coordinates does not change the physics: not that the components agree (they do not, and
`component_not_invariant` below exhibits a pair that differs), but that everything the model
actually asserts is built from contractions, and contractions do not move. -/
theorem dot_toFrameVector {c : FrameChange n ℝ f g} (hc : c.IsOrthonormal)
    (hk : ProductKind k₁ k₂ k)
    (x : InFrame f .vector k₁ (Fin n → ℝ)) (y : InFrame f .vector k₂ (Fin n → ℝ)) :
    (InFrame.dot hk (InFrame.toFrameVector c x) (InFrame.toFrameVector c y)).components
      = (InFrame.dot hk x y).components :=
  FrameLaws.dot_toFrameVector hc hk x y

/-- **The squared magnitude is invariant** — the diagonal case, and the one a kinetic or
potential energy is. -/
theorem normSq_toFrameVector {c : FrameChange n ℝ f g} (hc : c.IsOrthonormal)
    (hk : ProductKind k₁ k₁ k) (x : InFrame f .vector k₁ (Fin n → ℝ)) :
    (InFrame.normSq hk (InFrame.toFrameVector c x)).components
      = (InFrame.normSq hk x).components :=
  FrameLaws.normSq_toFrameVector hc hk x

/-- **A scalar reading is invariant, definitionally.** No matrix is consulted, so there is
nothing to prove and nothing to assume — in particular no orthonormality. That contrast is
the content: the scalar product's invariance is a *theorem with a hypothesis*, and a
scalar's is not a theorem at all. -/
theorem toFrameScalar_components' (x : InFrame f .scalar k ℝ) :
    (InFrame.toFrameScalar (g := g) x).components = x.components := by
  rw [InFrame.toFrameScalar, InFrame.components, InFrame.components]

/-! ## Orthonormal changes compose and are undone by their transpose, and every change is linear

What a computation that reorders, fuses or distributes changes of frame relies on. -/

/-- **Orthonormal changes compose to an orthonormal change.** A chain of rotations is
fused into one matrix without leaving the hypothesis of the invariance results. -/
theorem FrameChange.IsOrthonormal.comp {c₂ : FrameChange n ℝ g h} {c₁ : FrameChange n ℝ f g}
    (h₂ : c₂.IsOrthonormal) (h₁ : c₁.IsOrthonormal) : (c₂.comp c₁).IsOrthonormal :=
  FrameLaws.isOrthonormal_comp h₂ h₁

/-- **The transpose of an orthonormal change undoes it**, on components: the return trip is
`Cᵀ C`, which `IsOrthonormal` states to be the identity. `C Cᵀ` is `mulVec_mulVec_transpose`. -/
theorem mulVec_transpose_mulVec {c : FrameChange n ℝ f g} (hc : c.IsOrthonormal)
    (v : Fin n → ℝ) : c.transpose.mulVec (c.mulVec v) = v :=
  FrameLaws.mulVec_transpose_mulVec hc v

/-- **There and back**: a reading changed of frame by an orthonormal change and then by its
transpose is the reading. This order is `Cᵀ C = I`; the other is `toFrameVector_of_transpose`. -/
theorem toFrameVector_transpose {c : FrameChange n ℝ f g} (hc : c.IsOrthonormal)
    (x : InFrame f .vector k (Fin n → ℝ)) :
    InFrame.toFrameVector c.transpose (InFrame.toFrameVector c x) = x :=
  FrameLaws.toFrameVector_transpose hc x

/-- **The transpose of an orthonormal change is orthonormal**: `Cᵀ C = I` gives `C Cᵀ = I`,
because a one-sided inverse of a square matrix over a field is two-sided. -/
theorem FrameChange.IsOrthonormal.transpose {c : FrameChange n ℝ f g}
    (hc : c.IsOrthonormal) : c.transpose.IsOrthonormal :=
  FrameLaws.isOrthonormal_transpose hc

/-- **An orthonormal change undoes its transpose**, on components: the return trip in the
other order, `C Cᵀ`. With `mulVec_transpose_mulVec`, the transpose is the two-sided inverse. -/
theorem mulVec_mulVec_transpose {c : FrameChange n ℝ f g} (hc : c.IsOrthonormal)
    (w : Fin n → ℝ) : c.mulVec (c.transpose.mulVec w) = w :=
  FrameLaws.mulVec_mulVec_transpose hc w

/-- **Back and there**: a reading changed of frame by the transpose of an orthonormal change
and then by the change is the reading. -/
theorem toFrameVector_of_transpose {c : FrameChange n ℝ f g} (hc : c.IsOrthonormal)
    (y : InFrame g .vector k (Fin n → ℝ)) :
    InFrame.toFrameVector c (InFrame.toFrameVector c.transpose y) = y :=
  FrameLaws.toFrameVector_of_transpose hc y

/-- **A change of frame is additive on components.** No orthonormality is needed. -/
theorem mulVec_add (c : FrameChange n ℝ f g) (v w : Fin n → ℝ) :
    c.mulVec (v + w) = c.mulVec v + c.mulVec w :=
  FrameLaws.mulVec_add c v w

/-- **A change of frame commutes with the sum of two readings**, so a sum may be taken
before the change or after it. -/
theorem toFrameVector_add (hk : DifferenceKind k) (c : FrameChange n ℝ f g)
    (x y : InFrame f .vector k (Fin n → ℝ)) :
    InFrame.toFrameVector c (x.add hk y)
      = (InFrame.toFrameVector c x).add hk (InFrame.toFrameVector c y) :=
  FrameLaws.toFrameVector_add hk c x y

/-! ## And what is *not* invariant

Stated with a witness rather than left as a caveat. -/

/-- The quarter-turn of the plane, `[[0, −1], [1, 0]]` — the smallest concrete orthonormal
change of frame. -/
noncomputable def quarterTurn (f g : Frame) : FrameChange 2 ℝ f g :=
  FrameLaws.quarterTurn ℝ f g

/-- It is orthonormal, so the invariance theorems apply to it. -/
theorem quarterTurn_isOrthonormal (f g : Frame) : (quarterTurn f g).IsOrthonormal :=
  FrameLaws.quarterTurn_isOrthonormal f g

/-- **A component is not invariant, and here is the vector that shows it.** `(1, 0)` read in
`f` has first component `1`; the *same quantity* read in the quarter-turned frame has first
component `0`. This is not two vectors — it is one vector and two frames — which is exactly
why a per-component discipline cannot be a metrological guarantee, and why
`InFrame.component` lands at `scalar` variance with no invariance theorem attached to it. -/
theorem component_not_invariant (f g : Frame) (k : KindOfProperty) :
    ∃ x : InFrame f .vector k (Fin 2 → ℝ),
      (InFrame.toFrameVector (quarterTurn f g) x).components 0 ≠ x.components 0 :=
  FrameLaws.component_not_invariant f g k

end PropertyKindCalculus

end Blanket
