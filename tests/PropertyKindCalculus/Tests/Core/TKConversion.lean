/-
# Which matrix converts from a TK frame to its relative frame?

Frames Required Reading, "TK Frames" and "Defining a TK Frame Using Euler Angles"
https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html

The Stage 1 rule one-matrix-from-tk-frame-to-relative-frame gives uniqueness
*within* a reading of the rules. Does the definition fix that unique answer
*across* readings? Hold every relation except convertsVectors fixed. Its only
occurrence in the 48 rules is the exactly-one clause above.

Work at one fixed offset frame, its relative frame and its definition.
M ranges over rotation matrices, Q over SPICE quaternions. The three
alternatives are the cases of definition-states-one-of-three-forms and
the three exclusions. The angle case needs ordered, unit-resolved data
from the TK record. Three unordered occurrences do not supply that order.
-/

module

public import PropertyKindCalculus.Frame
import all PropertyKindCalculus.Frame

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.TKConversion

variable {M Q A : Type}

inductive Form where
  | matrix | quaternion | angles
  deriving DecidableEq

/-- A well-formed record after the form exclusions and cardinality checks.
The three angle-axis occurrences retain their slots, even at equal values. -/
inductive Record (M Q A : Type) where
  | matrix (m : M)
  | quaternion (q : Q)
  | angles (first second third : A)

def form : Record M Q A → Form
  | .matrix _ => .matrix
  | .quaternion _ => .quaternion
  | .angles .. => .angles

/-- In the quaternion case the argument of qMatrix is a unit SPICE
quaternion (stated-quaternion-has-unit-length). Its matrix is unique
(unit-spice-quaternion-represents-one-matrix). The two decoders are
parameters, so no convention or numerical tolerance is inferred here. -/
def denotes (qMatrix : Q → M) (orderedProduct : A → A → A → M) : Record M Q A → M
  | .matrix m => m
  | .quaternion q => qMatrix q
  | .angles a b c => orderedProduct a b c

/-- The existing exactly-one clause, with the two frames fixed. -/
def One (converts : M → Prop) : Prop :=
  ∃ m, converts m ∧ ∀ n, converts n → n = m

theorem singleton (m : M) : One (fun n => n = m) := ⟨m, rfl, fun _ h => h⟩

/-- The same definition and the same other facts admit either answer.
Only the interpretation of the conversion relation changes. -/
theorem independent {rest : Prop} (fixed : rest) (a b : M) (diff : a ≠ b) :
    ∃ r s : M → Prop, (rest ∧ One r) ∧ (rest ∧ One s) ∧ r a ∧ s b ∧ ¬ s a :=
  ⟨(· = a), (· = b), ⟨fixed, singleton a⟩, ⟨fixed, singleton b⟩, rfl, rfl, diff⟩

variable (qMatrix : Q → M) (orderedProduct : A → A → A → M)

/-- One candidate clause per form. Require the matrix supplied by that
form to convert vectors in the stated direction. -/
def Binds (selected : List Form) (d : Record M Q A) (converts : M → Prop) : Prop :=
  form d ∈ selected → converts (denotes qMatrix orderedProduct d)

/-- A satisfying reader exists even when every binding is requested. -/
theorem realized (d : Record M Q A) (selected : List Form) :
    ∃ r, One r ∧ Binds qMatrix orderedProduct selected d r :=
  ⟨_, singleton (denotes qMatrix orderedProduct d), fun _ => rfl⟩

/-- With the applicable clause, the whole conversion relation is forced.
The converse makes the strengthening necessary as well as sufficient. -/
theorem binding_iff {d : Record M Q A} {converts : M → Prop} {selected : List Form}
    (one : One converts) (covered : form d ∈ selected) :
    Binds qMatrix orderedProduct selected d converts ↔
      ∀ m, converts m ↔ m = denotes qMatrix orderedProduct d := by
  obtain ⟨x, yes, unique⟩ := one
  constructor
  · intro h m
    have eq := unique _ (h covered)
    exact ⟨fun hm => (unique m hm).trans eq.symm, fun e => (e.trans eq).symm ▸ yes⟩
  · exact fun h _ => (h _).mpr rfl

/-- Compare *all* possible readers, at any set of records. -/
def Determines (records : Record M Q A → Prop) (selected : List Form) : Prop :=
  ∀ d, records d → ∀ r s, One r → One s →
    Binds qMatrix orderedProduct selected d r → Binds qMatrix orderedProduct selected d s →
    ∀ m, r m ↔ s m

/-- Exact minimum in the language of one binding per form. Every occurring
form is indispensable as soon as two rotation matrices are available.
This also covers catalogues containing only a subset of the forms. -/
theorem determines_iff {a b : M} (diff : a ≠ b) (records : Record M Q A → Prop)
    (selected : List Form) :
    Determines qMatrix orderedProduct records selected ↔
      ∀ d, records d → form d ∈ selected := by
  constructor
  · intro h d hd
    apply Decidable.byContradiction
    intro miss
    have agree := h d hd _ _ (singleton a) (singleton b)
      (fun m => False.elim (miss m)) (fun m => False.elim (miss m)) a
    exact diff (agree.mp rfl)
  · intro h d hd r s hr hs br bs m
    exact ((binding_iff qMatrix orderedProduct hr (h d hd)).mp br m).trans
      ((binding_iff qMatrix orderedProduct hs (h d hd)).mp bs m).symm

/-- Generate exactly the required bindings from the forms in a finite catalogue. -/
def repair (ds : List (Record M Q A)) : List Form := (ds.map form).eraseDups

/-- The generated set works and is contained in every sufficient set.
The empty catalogue needs no binding. Repetition adds no obligation. -/
theorem least {a b : M} (diff : a ≠ b) (ds : List (Record M Q A)) :
    Determines qMatrix orderedProduct (· ∈ ds) (repair ds) ∧
    ∀ cs, Determines qMatrix orderedProduct (· ∈ ds) cs → repair ds ⊆ cs := by
  simp only [determines_iff qMatrix orderedProduct diff, repair]
  constructor
  · exact fun d hd => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
  · intro cs ok k hk
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hk)
    exact ok d hd

/-! ## Exact witness. A quarter turn about +Y and its inverse.
Both act from TK to RELATIVE in the two interpretations. -/

abbrev Change := FrameChange 3 Int ⟨"TK"⟩ ⟨"RELATIVE"⟩

def turn (sign : Int) : Change :=
  ⟨fun i j => match i, j with
    | 0, 2 => sign
    | 1, 1 => 1
    | 2, 0 => -sign
    | _, _ => 0⟩

def x : Fin 3 → Int := fun i => if i = 0 then 1 else 0

theorem opposite :
    (turn 1).mulVec x 2 = -1 ∧ (turn (-1)).mulVec x 2 = 1 := by decide +kernel

theorem distinct : turn 1 ≠ turn (-1) := by
  intro eq
  have h := opposite.1
  rw [eq, opposite.2] at h
  contradiction

example : (turn 1).IsOrthonormal ∧ (turn (-1)).IsOrthonormal := by
  unfold FrameChange.IsOrthonormal
  decide +kernel

/-! ## Why the angle case needs slots

NAIF coordinate rotations [90]₃, [90]₁, [−90]₃ in degrees.
Reversing the three occurrences preserves even the multiset. -/

inductive Step where
  | z | x | negZ

-- A repeated matrix record needs no fourth clause. Unit stands for a
-- singleton catalogue of unit SPICE quaternions.
def sample : List (Record Change Unit Step) :=
  [.matrix (turn 1), .angles .z .x .negZ, .quaternion (), .matrix (turn 1)]

example : repair sample = [.matrix, .angles, .quaternion] := by decide +kernel

theorem sample_minimum (q : Unit → Change) (e : Step → Step → Step → Change) :
    Determines q e (· ∈ sample) (repair sample) ∧
    ∀ cs, Determines q e (· ∈ sample) cs → repair sample ⊆ cs :=
  least q e distinct sample

def act : Step → (Fin 3 → Int) → Fin 3 → Int
  | .z, v => fun i => match i with | 0 => v 1 | 1 => -v 0 | 2 => v 2
  | .x, v => fun i => match i with | 0 => v 0 | 1 => v 2 | 2 => -v 1
  | .negZ, v => fun i => match i with | 0 => -v 1 | 1 => v 0 | 2 => v 2

theorem order_matters :
    ¬ ∃ read : List Step → Int,
      (∀ u v, u.Perm v → read u = read v) ∧
      ∀ a b c, read [a,b,c] = act a (act b (act c x)) 2 := by
  rintro ⟨read, same, correct⟩
  have h : read [.negZ, .x, .z] = read [.z, .x, .negZ] :=
    same _ _ (List.reverse_perm [Step.z, .x, .negZ])
  rw [correct, correct] at h
  exact (by decide +kernel :
    act .negZ (act .x (act .z x)) 2 ≠ act .z (act .x (act .negZ x)) 2) h

/-- info: 'PropertyKindCalculus.Tests.TKConversion.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least

/-- info: 'PropertyKindCalculus.Tests.TKConversion.binding_iff' does not depend on any axioms -/
#guard_msgs in #print axioms binding_iff

/-- info: 'PropertyKindCalculus.Tests.TKConversion.order_matters' depends on axioms: [propext] -/
#guard_msgs in #print axioms order_matters

/-- info: 'PropertyKindCalculus.Tests.TKConversion.opposite' depends on axioms: [propext] -/
#guard_msgs in #print axioms opposite

end PropertyKindCalculus.Tests.TKConversion

end Blanket
