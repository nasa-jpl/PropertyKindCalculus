/-
# Laws of the intended API that had no caller

The unused-declaration audit (`lake exe unused-audit`, `TOOLS.md` §7) reported these declarations
as reached by nothing: a transpose, four kind-preserving functions, two coverage-interval bounds,
an interval width, two prefix tables, a unit classification, two authored kind crossings. None is
dead code. Each is part of what its type means, and what it lacked was its *law*.

The laws are stated here, in one module that nothing imports, rather than beside each declaration:
a theorem is a kernel-checked user whichever module holds it, and adding these to the modules they
are about would rebuild every module downstream of the core for no change in what is proved. A law
moves beside its declaration the next time that module is edited for another reason.

The module is Mathlib-free, as the core is.
-/

module

public import PropertyKindCalculus.Frame
public import PropertyKindCalculus.Measurand
public import PropertyKindCalculus.Agreement
public import PropertyKindCalculus.UnitPrefix
public import PropertyKindCalculus.Paradigm.PlatformKinds
import all PropertyKindCalculus.Frame
import all PropertyKindCalculus.Measurand
import all PropertyKindCalculus.UnitPrefix
import all PropertyKindCalculus.Paradigm.PlatformKinds

public section Interface

namespace PropertyKindCalculus

/-! ## The transpose of a change of frame is an involution -/

namespace FrameChange

variable {n : Nat} {R : Type} {φ : Type} {f g : φ}

/-- The denotation of `transpose`: it swaps the two indices. -/
@[simp] theorem transpose_entry (c : FrameChange n R f g) (i j : Fin n) :
    c.transpose.entry i j = c.entry j i := by rfl

/-- **Round trip.** Transposing twice is the identity: `transpose` is its own inverse, from `g`
back to `f`. -/
@[simp] theorem transpose_transpose (c : FrameChange n R f g) : c.transpose.transpose = c := by rfl

end FrameChange

/-! ## The kind-preserving functions act on the magnitude alone -/

namespace Quantity

variable {k k₁ : KindOfProperty} {R : Type}

@[simp] theorem floor_magnitude [MathCarrierExt R] (a : Quantity k R) :
    (Quantity.floor a).magnitude = MathCarrierExt.floor a.magnitude := rfl

@[simp] theorem ceil_magnitude [MathCarrierExt R] (a : Quantity k R) :
    (Quantity.ceil a).magnitude = MathCarrierExt.ceil a.magnitude := rfl

@[simp] theorem round_magnitude [MathCarrierExt R] (a : Quantity k R) :
    (Quantity.round a).magnitude = MathCarrierExt.round a.magnitude := rfl

@[simp] theorem cbrt_magnitude [MathCarrierExt R] (h : PowerKind (1 / 3) k₁ k) (a : Quantity k₁ R) :
    (Quantity.cbrt h a).magnitude = MathCarrierExt.cbrt a.magnitude := rfl

end Quantity

/-! ## The coverage bounds are the estimate plus and minus σ -/

namespace Measurand

variable {k k₂ : KindOfProperty} {S R : Type}

/-- The upper bound is the scale-gated sum of the estimate and σ, at the measurand's kind. -/
theorem upper_eq [Carrier R] [MathCarrier R] (h : DifferenceKind k)
    (M : Measurand k k₂ S R) (s : S) :
    M.upper h s = Quantity.add h (M.estimate s) (M.sigma s) := by rfl

/-- The lower bound is the scale-gated difference of the estimate and σ. -/
theorem lower_eq [Sub R] [MathCarrier R] (h : DifferenceKind k)
    (M : Measurand k k₂ S R) (s : S) :
    M.lower h s = Quantity.sub h (M.estimate s) (M.sigma s) := by rfl

end Measurand

/-- The width of an interval is the upper endpoint minus the lower one. -/
@[simp] theorem IccQ.width_magnitude {k : KindOfProperty} (I : IccQ k Float) :
    I.width.magnitude = I.hi.q.magnitude - I.lo.q.magnitude := rfl

/-! ## The prefix tables are complete, ordered and unambiguous -/

/-- The SI table lists the 24 prefixes of the SI Brochure, from `10³⁰` down to `10⁻³⁰`. -/
theorem SIPrefix.all_exponents :
    SIPrefix.all.map (·.exponent)
      = [30, 27, 24, 21, 18, 15, 12, 9, 6, 3, 2, 1, -1, -2, -3, -6, -9, -12, -15, -18, -21, -24,
         -27, -30] := by decide

/-- No two SI prefixes share a symbol: a prefixed unit symbol reads back to one prefix. -/
theorem SIPrefix.all_symbols_nodup : (SIPrefix.all.map (·.symbol)).Nodup := by decide

/-- The binary table lists the eight IEC 80000-13 prefixes, from `2¹⁰` up to `2⁸⁰`. -/
theorem BinaryPrefix.all_exponents :
    BinaryPrefix.all.map (·.exponent) = [10, 20, 30, 40, 50, 60, 70, 80] := by decide

/-- No two binary prefixes share a symbol. -/
theorem BinaryPrefix.all_symbols_nodup : (BinaryPrefix.all.map (·.symbol)).Nodup := by decide

/-- No SI prefix symbol is a binary prefix symbol: the two families cannot be confused. -/
theorem SIPrefix.all_symbols_disjoint_binary :
    ∀ s ∈ SIPrefix.all.map (·.symbol), s ∉ BinaryPrefix.all.map (·.symbol) := by decide

/-- **§1.20 / §1.21.** A prefixed unit is a multiple, a submultiple, or carries the factor one,
and exactly one of the three. -/
theorem PrefixedUnit.multiple_or_submultiple (p : PrefixedUnit) :
    (p.IsMultiple ∧ ¬ p.IsSubmultiple ∧ p.exponent ≠ 0)
      ∨ (¬ p.IsMultiple ∧ p.IsSubmultiple ∧ p.exponent ≠ 0)
      ∨ (¬ p.IsMultiple ∧ ¬ p.IsSubmultiple ∧ p.exponent = 0) := by
  unfold PrefixedUnit.IsMultiple PrefixedUnit.IsSubmultiple
  omega

/-! ## The authored kind crossings keep the count -/

namespace Paradigm.Platform

/-- Reading a core count as a shard cap changes the kind and not the number. -/
@[simp] theorem coresAsShardCap_magnitude (c : Quantity coreCount Nat) :
    (coresAsShardCap c).magnitude = c.magnitude := by rfl

/-- Reading an element count as a shard cap changes the kind and not the number. -/
@[simp] theorem elementsAsShardCap_magnitude (n : Quantity elementCount Nat) :
    (elementsAsShardCap n).magnitude = n.magnitude := by rfl

end Paradigm.Platform

end PropertyKindCalculus

end Interface
