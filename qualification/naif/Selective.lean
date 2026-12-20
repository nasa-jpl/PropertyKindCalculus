module

public import Std

@[expose] public section

/- A key denotes a relation (including sort membership) on a fixed carrier.
   A logical change to the query itself must also invalidate its previous certificate. -/
namespace Stage
abbrev Model := String → List Nat → Prop
inductive Query where
  | atom (key : String) (args : List Nat)
  | pair (combine : Prop → Prop → Prop) (a b : Query)
  | bind (how : (Nat → Prop) → Prop) (body : Nat → Query)

def Query.eval (m : Model) : Query → Prop
  | .atom k xs => m k xs
  | .pair f a b => f (eval m a) (eval m b)
  | .bind f p => f (fun x => eval m (p x))

def Query.reads (k : String) : Query → Prop
  | .atom j _ => k = j
  | .pair _ a b => reads k a ∨ reads k b
  | .bind _ p => ∃ x, reads k (p x)

theorem transport (q : Query) (a b : Model)
    (same : ∀ k, q.reads k → a k = b k) : q.eval a = q.eval b := by
  induction q with
  | atom k xs => exact congrFun (same k (by simp [Query.reads])) xs
  | pair f p q ip iq =>
    simp only [Query.eval]
    rw [ip (fun k h => same k (Or.inl h)), iq (fun k h => same k (Or.inr h))]
  | bind f body ih =>
    simp only [Query.eval]
    exact congrArg f (funext fun x => ih x (fun k h => same k ⟨x,h⟩))

variable {I : Type}
def need (plan : I → Query) (target : I → Prop) (a b : Model) (k : String) :=
  a k ≠ b k ∧ ∃ i, target i ∧ (plan i).reads k
open Classical in
noncomputable def restore (a b : Model) (s : String → Prop) : Model :=
  fun k => if s k then a k else b k

/-- Exact least rollback for reusing unchanged inputs, including shared reads.
    Query equality is required separately. Truth alone may cost less. -/
theorem least (plan : I → Query) (target : I → Prop) (a b : Model) (s : String → Prop) :
    (∀ i, target i → ∀ k, (plan i).reads k → a k = restore a b s k) ↔
    ∀ k, need plan target a b k → s k := by
  constructor
  · rintro h k ⟨ne,i,hi,hk⟩
    apply Classical.byContradiction
    intro miss
    exact ne (by simpa [restore,miss] using h i hi k hk)
  · intro h i hi k hk
    by_cases hs : s k
    · simp [restore,hs]
    · have e : a k = b k := Classical.byContradiction fun ne => hs (h k ⟨ne,i,hi,hk⟩)
      simp [restore,hs,e]

theorem repaired (plan : I → Query) (target : I → Prop) (a b : Model)
    (i : I) (h : target i) :
    (plan i).eval a = (plan i).eval (restore a b (need plan target a b)) :=
  transport _ _ _ ((least plan target a b _).mpr (fun _ p => p) i h)

/-- Model-specific minimal repairs need no monotonicity. A complete binary search
    over distinct actions, with an explicit lower-bound check on all shorter paths. -/
def cheaper (ok : List Nat → Bool) : List Nat → List Nat → Nat → Bool
  | _, _, 0 => false
  | [], chosen, _ + 1 => ok chosen
  | x::xs, chosen, n+1 => cheaper ok xs chosen (n+1) || cheaper ok xs (x::chosen) n

inductive Choice : List Nat → List Nat → List Nat → Nat → Prop
  | done (s) : Choice [] s s 0
  | skip {x xs s r n} : Choice xs s r n → Choice (x::xs) s r n
  | take {x xs s r n} : Choice xs (x::s) r n → Choice (x::xs) s r (n+1)

theorem detected {xs s r n} (h : Choice xs s r n) (ok : List Nat → Bool)
    (hr : ok r = true) (budget : Nat) (lt : n < budget) :
    cheaper ok xs s budget = true := by
  induction h generalizing budget with
  | done => cases budget with
    | zero => omega
    | succ b => exact hr
  | skip _ ih =>
    cases budget with
    | zero => omega
    | succ b => exact Bool.or_eq_true_iff.mpr (.inl (ih hr _ lt))
  | take _ ih =>
    cases budget with
    | zero => omega
    | succ b => exact Bool.or_eq_true_iff.mpr (.inr (ih hr b (by omega)))

def optimal (ok : List Nat → Bool) (xs r : List Nat) :=
  Choice xs [] r r.length ∧ ok r = true ∧ ∀ t n, Choice xs [] t n → ok t = true → r.length ≤ n

theorem minimum (ok : List Nat → Bool) (xs r : List Nat) (valid : Choice xs [] r r.length) (passes : ok r = true)
    (lower : cheaper ok xs [] r.length = false) : optimal ok xs r := by
  refine ⟨valid, passes, ?_⟩
  intro t n h ht
  exact Nat.le_of_not_gt fun lt => by
    have e := detected h ok ht _ lt
    simp [lower] at e

end Stage
