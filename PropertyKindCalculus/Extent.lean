/-
# Extent — a kind of points paired with the kind of what separates them

A clock reading, a level and a Celsius temperature are *points*: where their zero lies is a
convention (the epoch, the reference, the ice point), so a reading changes when the
convention does. What separates two points is an *extent* (a duration, a gain): it does not
change, because the convention cancels in the difference. An extent is of another kind than
the points, and it has a true zero.

`ExtentKind p e` records that pairing. Whatever is laid off from a point, the half-width of
an interval about it in particular, is of the kind `e`.

  * For a level kind, `e` is its gain kind (`LevelKind.gainKind_extent`).
  * For a clock reading, `e` is the duration (`Paradigm.Clocked.timestamp_extent`).
  * At ratio scale the zero is not a convention, so a kind is its own extent kind
    (`ExtentKind.ofRatio`), and only there (`ExtentKind.self_iff`).

`DifferenceKind` does not draw this line: it holds at interval scale, where two readings may
be subtracted, and does not say that the result is of another kind.

Like `ProductKind`, the witness checks scales and records a claim about the two kinds. That
`duration` is what separates two timestamps, and `mass` is not, is the claim its author makes.
-/

module

public import PropertyKindCalculus.Kind

public section Interface

namespace PropertyKindCalculus

/-- **Smart constructor**, the scale read off a concrete kind. Stating the conclusion as
`IsRational`, where `rfl` alone would state an equation of scales, keeps terms that carry the
proof rewritable. -/
theorem KindOfProperty.IsRational.ofScale {k : KindOfProperty} (h : k.scale = .ratio := by rfl) :
    k.IsRational := h

/-- **A kind-level extent law.** `extent` is the kind of what separates two properties of the
kind `point`. The points must be ordered, or nothing lies between two of them. The extent must
be ratio-scale: its zero is "no separation", which no convention moves. -/
structure ExtentKind (point extent : KindOfProperty) : Prop where
  /-- The points are ordered (ordinal, interval or ratio scale). -/
  pointOrdered : point.scale.AllowsOrder
  /-- The extent has a true zero. -/
  extentRational : extent.IsRational

namespace ExtentKind

/-- **Smart constructor**, both scales read off concrete kinds. -/
theorem ofScale {p e : KindOfProperty} (hp : p.scale.AllowsOrder := by trivial)
    (he : e.IsRational := by exact KindOfProperty.IsRational.ofScale) : ExtentKind p e := ⟨hp, he⟩

/-- A ratio-scale kind is its own extent kind: its zero is not a convention. -/
theorem ofRatio {k : KindOfProperty} (hk : k.IsRational) : ExtentKind k k :=
  ⟨by rw [(hk : k.scale = .ratio)]; trivial, hk⟩

/-- **A kind is its own extent kind exactly at ratio scale.** So neither a level kind
(ordinal) nor a timestamp (interval) can be paired with itself. -/
theorem self_iff {k : KindOfProperty} : ExtentKind k k ↔ k.IsRational :=
  ⟨fun h => h.extentRational, ofRatio⟩

end ExtentKind

/-- **The laws a carrier needs for an extent to be laid off from a point.** Addition commutes
past a second addend and preserves order both ways, and `a - b` is the lower bound it is meant
to be. They hold for `Int` and `Nat` (truncated subtraction included) here, and for every
ordered cancellative commutative monoid with Mathlib's `OrderedSub`, `ℝ` included, in
`PropertyKindCalculus.BoundsReal`. They fail for `Float`, whose addition rounds. -/
class LawfulExtentCarrier (R : Type) [Add R] [Sub R] [LE R] : Prop where
  /-- Two additions can be exchanged. -/
  add_right_comm : ∀ a b c : R, a + b + c = a + c + b
  /-- Adding the same amount to both sides changes no comparison. -/
  add_le_add_iff : ∀ a b c : R, a + c ≤ b + c ↔ a ≤ b
  /-- Subtraction is the lower adjoint of addition. -/
  sub_le_iff : ∀ a b c : R, a - b ≤ c ↔ a ≤ c + b

instance : LawfulExtentCarrier Int where
  add_right_comm := Int.add_right_comm
  add_le_add_iff _ _ _ := by omega
  sub_le_iff _ _ _ := by omega

instance : LawfulExtentCarrier Nat where
  add_right_comm := Nat.add_right_comm
  add_le_add_iff _ _ _ := by omega
  sub_le_iff _ _ _ := by omega

end PropertyKindCalculus

end Interface
