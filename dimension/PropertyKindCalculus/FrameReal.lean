/-
# FrameReal — what survives a change of frame, proved at the specification carrier

`PropertyKindCalculus.Frame` defines the structure: readings indexed by frame, the three
variances, and the actions that implement their transformation laws. It proves nothing,
because a statement about a sum of products needs ring laws and the Mathlib-free core does
not carry them. This module supplies them at `ℝ`, exactly as `QuantityReal` supplies the
specification carrier for `Quantity`.

Three results, and they are the requirement rather than a convenience:

  * **functoriality** — reading in the same frame changes nothing, and reading in `g` and
    then in `h` is reading in `h` (`toFrameVector_self`, `toFrameVector_comp`). Without these,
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

The hypothesis throughout is `IsOrthonormal`, never a field of `FrameChange` or of a kernel —
a general linear change of frame is a perfectly good thing to define, and it does not preserve
the dot product. Making orthonormality a hypothesis is what lets the type say the first and
the theorem say the second.

A reading changes frame only inside a `FrameKernel`, which computes the change from its
definitions. The laws about readings are therefore laws about a kernel's frames; the laws
about `FrameChange` are the matrix facts they rest on.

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

variable {n : Nat} {φ : Type} {f g h : φ} {k k₁ k₂ : KindOfProperty}
  {K : FrameKernel φ n ℝ}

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

/-- **Reading in the same frame changes nothing.** -/
@[simp] theorem toFrameVector_self (hK : K.IsOrthonormal) {f : K.Frame}
    (x : InFrame f .vector k (Fin n → ℝ)) : InFrame.toFrameVector f x = x :=
  FrameLaws.toFrameVector_self hK x

/-- **Two changes compose.** Going `f → g` and then `g → h` is going `f → h` by the
composite — so a frame change can be undone, and a chain of them is a single one. -/
theorem mulVec_comp (c₂ : FrameChange n ℝ g h) (c₁ : FrameChange n ℝ f g) (v : Fin n → ℝ) :
    (c₂.comp c₁).mulVec v = c₂.mulVec (c₁.mulVec v) :=
  FrameLaws.mulVec_comp c₂ c₁ v

/-- **The route does not matter.** Reading in `g` and then in `h` is reading in `h`, so a
chain of changes is a single one and every path between two frames agrees. -/
theorem toFrameVector_comp (hK : K.IsOrthonormal) {f : K.Frame} (g h : K.Frame)
    (x : InFrame f .vector k (Fin n → ℝ)) :
    InFrame.toFrameVector h (InFrame.toFrameVector g x) = InFrame.toFrameVector h x :=
  FrameLaws.toFrameVector_comp hK g h x

/-! ## The invariance result -/

/-- **The scalar product is the same in every frame of an orthonormal kernel.**

`(C x) · (C y) = x · y`, with `C` the kernel's change. Expanding both matrix actions and exchanging the order of
summation collects the frame's entries into `Σᵢ C i j · C i l`, which orthonormality
collapses to `δⱼₗ` — so the frame leaves the expression entirely and what remains is the
contraction in the original frame.

This is the theorem the whole module is for. Every scalar a mechanical model reads off a
configuration is a contraction of vector quantities — kinetic energy `½ m (v·v)`, potential
energy, work `F·d`, a modulus — so *this* is the sense in which choosing Cartesian
coordinates does not change the physics: not that the components agree (they do not, and
`component_not_invariant` below exhibits a pair that differs), but that everything the model
actually asserts is built from contractions, and contractions do not move. -/
theorem dot_toFrameVector (hK : K.IsOrthonormal) {f : K.Frame} (g : K.Frame)
    (hk : ProductKind k₁ k₂ k)
    (x : InFrame f .vector k₁ (Fin n → ℝ)) (y : InFrame f .vector k₂ (Fin n → ℝ)) :
    (InFrame.dot hk (InFrame.toFrameVector g x) (InFrame.toFrameVector g y)).components
      = (InFrame.dot hk x y).components :=
  FrameLaws.dot_toFrameVector hK g hk x y

/-- **The squared magnitude is invariant** — the diagonal case, and the one a kinetic or
potential energy is. -/
theorem normSq_toFrameVector (hK : K.IsOrthonormal) {f : K.Frame} (g : K.Frame)
    (hk : ProductKind k₁ k₁ k) (x : InFrame f .vector k₁ (Fin n → ℝ)) :
    (InFrame.normSq hk (InFrame.toFrameVector g x)).components
      = (InFrame.normSq hk x).components :=
  FrameLaws.normSq_toFrameVector hK g hk x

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

/-- **There and back**: a reading read in `g` and then in its own frame again is the reading. -/
theorem toFrameVector_roundTrip (hK : K.IsOrthonormal) {f : K.Frame} (g : K.Frame)
    (x : InFrame f .vector k (Fin n → ℝ)) :
    InFrame.toFrameVector f (InFrame.toFrameVector g x) = x :=
  FrameLaws.toFrameVector_roundTrip hK g x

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

/-- **A change of frame is additive on components.** No orthonormality is needed. -/
theorem mulVec_add (c : FrameChange n ℝ f g) (v w : Fin n → ℝ) :
    c.mulVec (v + w) = c.mulVec v + c.mulVec w :=
  FrameLaws.mulVec_add c v w

/-- **A change of frame commutes with the sum of two readings**, so a sum may be taken
before the change or after it. -/
theorem toFrameVector_add (hk : DifferenceKind k) {f : K.Frame} (g : K.Frame)
    (x y : InFrame f .vector k (Fin n → ℝ)) :
    InFrame.toFrameVector g (x.add hk y)
      = (InFrame.toFrameVector g x).add hk (InFrame.toFrameVector g y) :=
  FrameLaws.toFrameVector_add hk g x y

/-- **Pooling loses which worker read what, unless the workers agree.** `A x + B y` is a
function of `x + y`, for every pair of readings, exactly when `A = B`. -/
theorem pooled_recovery_iff (A B : FrameChange n ℝ f g) :
    (∃ r : (Fin n → ℝ) → (Fin n → ℝ), ∀ x y : Fin n → ℝ, r (x + y) = A.mulVec x + B.mulVec y)
      ↔ A = B :=
  FrameLaws.pooled_recovery_iff A B

/-! ## A kernel's changes are coherent -/

/-- **Every change of an orthonormal kernel is orthonormal.** -/
theorem change_isOrthonormal (hK : K.IsOrthonormal) (f g : K.Frame) :
    (K.change f g).IsOrthonormal :=
  FrameLaws.change_isOrthonormal hK f g

/-- **Every path between two frames is the same change.** -/
theorem change_comp (hK : K.IsOrthonormal) (f g h : K.Frame) :
    (K.change g h).comp (K.change f g) = K.change f h :=
  FrameLaws.change_comp hK f g h

/-- **A grounded kernel's change along a definition is the defined matrix.** -/
theorem change_fixedOffset (hK : K.IsOrthonormal) (hg : K.Grounded) {f relative : φ}
    {toRelative : FrameChange n ℝ f relative}
    (hf : K.definition f = .fixedOffset relative toRelative) :
    K.change ⟨f⟩ ⟨relative⟩ = toRelative.retag _ _ :=
  FrameLaws.change_fixedOffset hK hg hf

/-- **And against a definition, its transpose.** -/
theorem change_to_fixedOffset (hK : K.IsOrthonormal) (hg : K.Grounded) {f relative : φ}
    {toRelative : FrameChange n ℝ f relative}
    (hf : K.definition f = .fixedOffset relative toRelative) :
    K.change ⟨relative⟩ ⟨f⟩ = toRelative.transpose.retag _ _ :=
  FrameLaws.change_to_fixedOffset hK hg hf

/-! ## And what is *not* invariant

Stated with a witness rather than left as a caveat. -/

/-- The quarter-turn of the plane, `[[0, −1], [1, 0]]` — the smallest concrete orthonormal
change of frame. -/
noncomputable def quarterTurn (f g : φ) : FrameChange 2 ℝ f g :=
  FrameLaws.quarterTurn ℝ f g

/-- It is orthonormal, so the invariance theorems apply to it. -/
theorem quarterTurn_isOrthonormal (f g : φ) : (quarterTurn f g).IsOrthonormal :=
  FrameLaws.quarterTurn_isOrthonormal f g

/-- **A component is not invariant, and here is the vector that shows it.** `(1, 0)` read in
the base frame of the quarter-turn kernel has first component `1`; the *same quantity* read in
its turned frame has first component `0`. This is not two vectors — it is one vector and two
frames — which is exactly why a per-component discipline cannot be a metrological guarantee,
and why `InFrame.component` lands at `scalar` variance with no invariance theorem attached. -/
theorem component_not_invariant (k : KindOfProperty) :
    ∃ x : InFrame (FrameLaws.quarterTurnBase ℝ) .vector k (Fin 2 → ℝ),
      (InFrame.toFrameVector (FrameLaws.quarterTurned ℝ) x).components 0 ≠ x.components 0 :=
  FrameLaws.component_not_invariant k

end PropertyKindCalculus

end Blanket
