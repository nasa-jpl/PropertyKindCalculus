/-
# Extent — a kind of points paired with the kind of what separates them

A clock reading, a level and a Celsius temperature are *points*: where their zero lies is a
convention (the epoch, the reference, the ice point), so a reading changes when the
convention does. What separates two points is an *extent* (a duration, a gain): it does not
change, because the convention cancels in the difference. An extent is of another kind than
the points, and it has a true zero.

`ExtentKind p e` records that pairing. Whatever is laid off from a point, the half-width of
an interval about it in particular, is of the kind `e`.

**Who may state a pairing.** A dimension or a scale does not decide which kind separates two
points: `mass` is ratio-scale, and it does not separate two clock readings. So the constructor
is sealed, and there are three ways to a witness:

  * *checked*: a ratio-scale kind with itself (`ExtentKind.ofRatio`), because its zero is not a
    convention. At no other scale is a kind its own extent kind (`ExtentKind.self_iff`);
  * *derived*: a level kind with its own gain kind (`LevelKind.gainKind_extent`), which is
    computed from the level kind;
  * *on authority*: any other pair, by the command `extent_pairing`
    (`PropertyKindCalculus.ExtentRegistry`), which requires the document and the item that say
    so, checks what can be checked, and puts the pairing in a list.

**What the seal is.** The third field of `ExtentKind` is `ExtentKind.Authorized p e`, an opaque
proposition: no proof of it is found by unfolding, and the one constant that proves it has no
name that can be written in a source file. A private constructor alone would not do, because the
tactic `constructor` applies it. A metaprogram can still build any term, and a file of this package
can open the seal with `import all PropertyKindCalculus.Extent`; `lake exe unused-audit --gate`
reads the built library and refuses a witness that none of the three ways made.

Since the seal is opaque, `ExtentKind timestamp mass` is not refuted, it is unavailable: neither
it nor its negation has a proof.

`DifferenceKind` does not draw this line: it holds at interval scale, where two readings may
be subtracted, and does not say that the result is of another kind.
-/

module

public import PropertyKindCalculus.Level
meta import Lean.Elab.Command

public section Interface

namespace PropertyKindCalculus

/-- **Smart constructor**, the scale read off a concrete kind. Stating the conclusion as
`IsRational`, where `rfl` alone would state an equation of scales, keeps terms that carry the
proof rewritable. -/
theorem KindOfProperty.IsRational.ofScale {k : KindOfProperty} (h : k.scale = .ratio := by rfl) :
    k.IsRational := h

/-- The seal: a predicate that holds of every pair, with the proof, neither of which unfolds. -/
private opaque extentSeal :
    { P : KindOfProperty → KindOfProperty → Prop // ∀ p e, P p e } :=
  ⟨fun _ _ => True, fun _ _ => trivial⟩

/-- **The pairing was made by one of the three ways** (see the module documentation). It has no
content beyond that: it is opaque, so that nothing outside this library proves it. -/
def ExtentKind.Authorized (point extent : KindOfProperty) : Prop := extentSeal.1 point extent

private theorem ExtentKind.grant (p e : KindOfProperty) : Authorized p e := extentSeal.2 p e

-- The proof the command `extent_pairing` uses in other modules. A numeric name component cannot
-- be written in a source file, and the underscore keeps `exact?` from suggesting it.
open Lean Elab Command in
run_cmd liftCoreM do
  let grant ← getConstInfo ``ExtentKind.grant
  addDecl <| .thmDecl {
    name := .num (``ExtentKind.Authorized ++ `_grant) 0, levelParams := [], type := grant.type
    value := mkConst ``ExtentKind.grant }

/-- **A kind-level extent law.** `extent` is the kind of what separates two properties of the
kind `point`. The points must be ordered, or nothing lies between two of them. The extent must
be ratio-scale: its zero is "no separation", which no convention moves. The pairing itself must
be checked, derived or cited (see the module documentation), so the constructor is sealed. -/
structure ExtentKind (point extent : KindOfProperty) : Prop where
  private mk ::
  /-- The points are ordered (ordinal, interval or ratio scale). -/
  pointOrdered : point.scale.AllowsOrder
  /-- The extent has a true zero. -/
  extentRational : extent.IsRational
  /-- The pairing was made by one of the three ways. -/
  authorized : ExtentKind.Authorized point extent

namespace ExtentKind

/-- A ratio-scale kind is its own extent kind: its zero is not a convention. -/
theorem ofRatio {k : KindOfProperty} (hk : k.IsRational) : ExtentKind k k :=
  ⟨by rw [(hk : k.scale = .ratio)]; trivial, hk, grant k k⟩

/-- **A kind is its own extent kind exactly at ratio scale.** So neither a level kind
(ordinal) nor a timestamp (interval) can be paired with itself. -/
theorem self_iff {k : KindOfProperty} : ExtentKind k k ↔ k.IsRational :=
  ⟨fun h => h.extentRational, ofRatio⟩

end ExtentKind

/-- The extent of a level is a gain: the gain kind is computed from the level kind, so nothing
is claimed. -/
theorem LevelKind.gainKind_extent (k : LevelKind) : ExtentKind k.toKind k.gainKind :=
  ⟨k.toKind_allowsOrder, k.gainKind_isRational, ExtentKind.grant _ _⟩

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
