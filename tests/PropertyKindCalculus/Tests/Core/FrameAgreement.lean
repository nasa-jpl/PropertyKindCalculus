/-
# A single component detects a 3–1–3 order error

The slots carry coordinate quarter turns about Z, X and Z, the last
with opposite sign. See NAIF eul2m_c, Particulars, for the coordinate
matrices at +π/2, +π/2 and −π/2 in written product order.
https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/eul2m_c.html
Reversing the slots preserves all three single-turn
observations. With all turns on, +X goes to −Z in the stated order and
to +Z in reverse. In the other four orders the Z turns cancel.
-/

module

public import PropertyKindCalculus
import all PropertyKindCalculus.Frame

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.FrameAgreement

open FrameChange

abbrev Vec := Fin 3 → Int

def vec (x y z : Int) : Vec
  | 0 => x
  | 1 => y
  | 2 => z

def basis (j : Fin 3) : Vec := fun i => if i = j then 1 else 0

def turn (i : Fin 3) (on : Bool) (v : Vec) : Vec :=
  if !on then v else
    match i with
    | 0 => vec (v 1) (-v 0) (v 2)
    | 1 => vec (v 0) (v 2) (-v 1)
    | 2 => vec (-v 1) (v 0) (v 2)

def order : List (Fin 3) := [0, 1, 2]

def off : Fin 3 → Bool := fun _ => false

def reader (x : Fin 3 → Bool) : FrameChange 3 Int ⟨"a"⟩ ⟨"b"⟩ :=
  ⟨fun i j => turn 0 (x 0) (turn 1 (x 1) (turn 2 (x 2) (basis j))) i⟩

def undo : FrameChange 3 Int ⟨"b"⟩ ⟨"a"⟩ := ⟨fun i j => basis j i⟩

def readZ (act : Vec → Vec) := act (basis 0) 2

theorem staged : ByStages reader off order := by
  refine ⟨by decide, turn, fun _ _ _ _ e => e, ?_⟩
  intro x v
  funext i
  change (reader x).entry i 0 * v 0 + ((reader x).entry i 1 * v 1 +
    ((reader x).entry i 2 * v 2 + 0)) = _
  match i with
  | 0 | 1 | 2 =>
    cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
      simp +decide [reader, order, turn, vec, basis, h₀, h₁, h₂]

theorem inverse (v : Vec) : (reader off).mulVec (undo.mulVec v) = v := by
  have same (w : Vec) : undo.mulVec w = w := by
    funext i
    change basis 0 i * w 0 + (basis 1 i * w 1 + (basis 2 i * w 2 + 0)) = _
    match i with
    | 0 | 1 | 2 => simp +decide [basis]
  exact (same _).trans (same v)

def allOn : Fin 3 → Bool := fun _ => true

/-- Check every order, including permutations that are neither forward nor reverse. -/
theorem separates (r : List (Fin 3)) (h : order.Perm r) :
    readZ (predict reader off undo r allOn) = readZ (reader allOn).mulVec → r = order := by
  have check : ∀ i j k : Fin 3, [i, j, k].Nodup →
      readZ (predict reader off undo [i, j, k] allOn) = readZ (reader allOn).mulVec →
      [i, j, k] = order := by decide +kernel
  have len : r.length = 3 := h.length_eq.symm
  match r with
  | [i, j, k] => exact check i j k (h.nodup staged.1)
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at len

/-- One scalar suffices after the baseline and three single turns. -/
theorem agreement {c : (Fin 3 → Bool) → FrameChange 3 Int ⟨"a"⟩ ⟨"b"⟩}
    {q : List (Fin 3)} (hc : ByStages c off q) (perm : order.Perm q)
    (base : (c off).mulVec = (reader off).mulVec)
    (single : ∀ i : Fin 3, (c (fun j => decide (j = i))).mulVec =
      (reader (fun j => decide (j = i))).mulVec)
    (probe : readZ (c allOn).mulVec = -1) :
    q = order ∧ ∀ (x : Fin 3 → Bool) {k : KindOfProperty} (z : InFrame ⟨"a"⟩ .vector k Vec),
      InFrame.toFrameVector (c x) z = InFrame.toFrameVector (reader x) z := by
  refine agree_of_probe staged hc perm undo inverse base ?_ readZ allOn separates probe
  intro i u
  cases u
  · simp [off]; exact base
  · simpa [off] using single i

-- All premises are inhabited, including the reading at the mixed setting.
example := agreement staged (.refl _) rfl (fun _ => rfl) (by decide +kernel)

/-- A second reader with exactly the same turns, applied in reverse. -/
def reversed (x : Fin 3 → Bool) : FrameChange 3 Int ⟨"a"⟩ ⟨"b"⟩ :=
  ⟨fun i j => turn 2 (x 2) (turn 1 (x 1) (turn 0 (x 0) (basis j))) i⟩

example : reversed off = reader off := rfl

example (i : Fin 3) : reversed (fun j => decide (j = i)) = reader (fun j => decide (j = i)) := by
  match i with
  | 0 | 1 | 2 => rfl

example : readZ (reversed allOn).mulVec = 1 ∧ readZ (reader allOn).mulVec = -1 := by
  decide +kernel

/-- info: 'PropertyKindCalculus.FrameChange.agree_of_probe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FrameChange.agree_of_probe

/-- info: 'PropertyKindCalculus.Tests.FrameAgreement.agreement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms agreement

end PropertyKindCalculus.Tests.FrameAgreement

end Blanket
