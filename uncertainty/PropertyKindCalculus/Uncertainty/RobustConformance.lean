/-
# How much uncertainty can a finite conformance test tolerate?

A prediction encloses one estimate in a closed interval. Use a common exact
tick size and round the bounds outwards before planning. Each model and test
can have its own initial allowance. How much further can *both* sides widen
while we can still force the decision within a given number of observations?

The guarantee is conditional on enclosure. A standard uncertainty alone
does not guarantee enclosure. We allow every combination of readings in
the intervals. Known correlations can make a smaller suite sufficient.
-/

module

public import PropertyKindCalculus.Conformance
public import PropertyKindCalculus.Uncertainty.Roles

@[expose] public section Blanket

namespace PropertyKindCalculus.Uncertainty.RobustConformance

open PropertyKindCalculus.Conformance

variable {k : KindOfProperty} {H T D : Type}

/-- A location and an explicit nonnegative error allowance in the same kind. -/
structure Prediction (k : KindOfProperty) where
  estimate : Estimate k Int
  allowance : Quantity k Nat
  scale : k.scale.AllowsDifference := by trivial

/-- Widen each side by the extra allowance. -/
def window (p : Prediction k) (extra : Quantity k Nat) : IccQ k Int :=
  IccQ.about p.estimate.q ⟨↑p.allowance.magnitude + (extra.magnitude : Int)⟩
    ⟨by have h := p.scale; cases e : k.scale <;> simp_all [ScaleType.AllowsDifference,
      ScaleType.AllowsOrder]⟩

/-- Touching endpoints count as a common reading. -/
def apart (a b : Prediction k) (extra : Quantity k Nat) : Bool :=
  let x := window a extra
  let y := window b extra
  decide (x.hi.q.magnitude < y.lo.q.magnitude ∨ y.hi.q.magnitude < x.lo.q.magnitude)

/-- Exact geometric criterion, including unequal allowances and singleton intervals. -/
theorem apart_iff (a b : Prediction k) (extra : Quantity k Nat) :
    apart a b extra = true ↔
      ¬ ∃ y, (window a extra).Mem y ∧ (window b extra).Mem y := by
  simp only [apart, decide_eq_true_eq, window, IccQ.Mem, LowerBound.le, UpperBound.ge,
    IccQ.about_lo, IccQ.about_hi]
  constructor
  · rintro h ⟨y, hy, hy'⟩
    omega
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    exact ⟨⟨max (window a extra).lo.q.magnitude (window b extra).lo.q.magnitude⟩, by
      simp only [window, IccQ.about_lo]; omega⟩

/-- With no error on either side this recovers the exact reading test. -/
theorem apart_zero (a b : Prediction k)
    (ha : a.allowance.magnitude = 0) (hb : b.allowance.magnitude = 0) :
    apart a b ⟨0⟩ = true ↔ a.estimate.magnitude ≠ b.estimate.magnitude := by
  simp only [apart, decide_eq_true_eq, window, IccQ.about_lo, IccQ.about_hi,
    Estimate.magnitude, ha, hb]
  omega

/-- Finite design problem. Only models changing the requested decision matter. -/
structure Design (k : KindOfProperty) (H T D : Type) where
  predict : H → T → Prediction k
  decision : H → D
  ref : H
  models : List H
  pool : List T

variable (p : Design k H T D)

/-- Every listed model compatible with the reference readings gives its decision. -/
def Sufficient (extra : Quantity k Nat) (suite : List T) : Prop :=
  ∀ h ∈ p.models, (∀ t ∈ suite, ∃ y, (window (p.predict h t) extra).Mem y ∧
    (window (p.predict p.ref t) extra).Mem y) → p.decision h = p.decision p.ref

variable [DecidableEq D]

/-- Retain just the alternatives that would change the decision. -/
def rivals := p.models.filter fun h => decide (p.decision h ≠ p.decision p.ref)

/-- Compare each rival only with the reference. -/
def detects (extra : Quantity k Nat) (h : H) (t : T) :=
  apart (p.predict h t) (p.predict p.ref t) extra

theorem sufficient_iff {e : Quantity k Nat} {ts : List T} :
    Sufficient p e ts ↔ Separates (detects p e) (rivals p) ts := by
  simp only [Sufficient, Separates, rivals, List.mem_filter, decide_eq_true_eq, detects, apart_iff]
  constructor
  · rintro ok h ⟨m, wrong⟩
    apply Classical.byContradiction
    intro no
    exact wrong (ok h m fun t mt => Classical.byContradiction fun bad => no ⟨t, mt, bad⟩)
  · intro sep h m pass
    apply Decidable.byContradiction
    intro wrong
    obtain ⟨t, mt, diff⟩ := sep h ⟨m, wrong⟩
    exact diff (pass t mt)

/-- Test a candidate number of additional ticks with a bounded search. -/
def feasible (budget n : Nat) :=
  (search (detects p ⟨n⟩) p.pool budget (rivals p)).isSome

theorem feasible_iff {budget n : Nat} :
    feasible p budget n = true ↔
      ∃ ts, ts ⊆ p.pool ∧ Sufficient p ⟨n⟩ ts ∧ ts.length ≤ budget := by
  simp only [feasible, search_iff, sufficient_iff]

theorem downward {budget i j : Nat} (le : i ≤ j) (ok : feasible p budget j) :
    feasible p budget i := by
  obtain ⟨ts, sub, sep, size⟩ := (search_iff _ _).mp ok
  refine (search_iff _ _).mpr ⟨ts, sub, ?_, size⟩
  intro h mh
  obtain ⟨t, mt, hit⟩ := sep h mh
  refine ⟨t, mt, ?_⟩
  simp only [detects, apart, decide_eq_true_eq, window, IccQ.about_lo, IccQ.about_hi] at hit ⊢
  omega

/-- Last true index of a decreasing predicate, given a feasible lower endpoint. -/
def highest (ok : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi + 1) / 2
    if ok mid then highest ok mid hi else highest ok lo (mid - 1)
  else lo
termination_by hi - lo
decreasing_by all_goals omega

theorem highest_spec (ok : Nat → Bool) (down : ∀ {i j}, i ≤ j → ok j → ok i)
    (lo hi : Nat) (le : lo ≤ hi) (base : ok lo) :
    highest ok lo hi ≤ hi ∧ ok (highest ok lo hi) ∧ ∀ j ≤ hi, ok j → j ≤ highest ok lo hi := by
  induction lo, hi using highest.induct ok with
  | case1 lo hi lt mid good ih =>
    rw [highest, ite_eq_left lt, ite_eq_left good]
    exact ih (by omega) good
  | case2 lo hi lt mid bad ih =>
    rw [highest, ite_eq_left lt, ite_eq_right bad]
    obtain ⟨bound, valid, best⟩ := ih (by omega) base
    refine ⟨Nat.le_trans bound (by omega), valid, fun j hj yes => best j ?_ yes⟩
    have nle : ¬ mid ≤ j := fun h => bad (down h yes)
    omega
  | case3 lo hi ge =>
    rw [highest, ite_eq_right ge]
    exact ⟨le, base, by intros; omega⟩

/-- Maximise the additional common allowance up to a requested cap, then
minimise the number of observations at that allowance. Bisection takes
logarithmically many calls to the potentially exponential finite search.
A cap also gives a finite answer when all models share the decision. -/
def select (budget : Nat) (cap : Quantity k Nat) : Option (Quantity k Nat × List T) :=
  if feasible p budget 0 then
    let e : Quantity k Nat := ⟨highest (feasible p budget) 0 cap.magnitude⟩
    (synthesize (detects p e) p.pool (rivals p)).map (e, ·)
  else none

variable {p} {budget : Nat} {cap e : Quantity k Nat} {ts : List T}

/-- The winning suite is allowed, within budget and sufficient. No feasible
suite tolerates more within the cap, and none as robust is shorter. -/
theorem optimal (found : select p budget cap = some (e, ts)) :
    ts ⊆ p.pool ∧ ts.length ≤ budget ∧ Sufficient p e ts ∧ e.magnitude ≤ cap.magnitude ∧
    (∀ r : Quantity k Nat, r.magnitude ≤ cap.magnitude → ∀ us : List T, us ⊆ p.pool →
      us.length ≤ budget → Sufficient p r us → r.magnitude ≤ e.magnitude) ∧
    ∀ us : List T, us ⊆ p.pool → Sufficient p e us → ts.length ≤ us.length := by
  unfold select at found
  split at found
  · rename_i base
    obtain ⟨us, sol, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    obtain ⟨capOk, valid, best⟩ :=
      highest_spec _ (downward p) 0 cap.magnitude (Nat.zero_le _) base
    obtain ⟨sub, sep, short⟩ := minimum sol
    obtain ⟨ws, allowed, good, size⟩ := (feasible_iff p).mp valid
    exact ⟨sub, Nat.le_trans (short ws allowed ((sufficient_iff p).mp good)) size,
      (sufficient_iff p).mpr sep, capOk,
      fun r le vs inside len ok => best _ le ((feasible_iff p).mpr ⟨vs, inside, ok, len⟩),
      fun vs inside ok => short vs inside ((sufficient_iff p).mp ok)⟩
  · contradiction

/-- When the cap is slack, optimality extends to every allowance. -/
theorem global_optimal (found : select p budget cap = some (e, ts))
    (slack : e.magnitude < cap.magnitude) {r : Quantity k Nat} {us : List T}
    (sub : us ⊆ p.pool) (size : us.length ≤ budget) (ok : Sufficient p r us) :
    r.magnitude ≤ e.magnitude := by
  obtain ⟨_, _, _, _, best, _⟩ := optimal found
  apply Decidable.byContradiction
  intro higher
  have next := downward p (i := e.magnitude + 1) (j := r.magnitude) (by omega)
    ((feasible_iff p).mpr ⟨us, sub, ok, size⟩)
  obtain ⟨vs, inside, sufficient, len⟩ := (feasible_iff p).mp next
  exact Nat.not_succ_le_self _ (best ⟨e.magnitude + 1⟩ slack vs inside len sufficient)

/-- Failure means even the original enclosures admit no sufficient suite
within budget. Widening can never repair that failure. -/
theorem select_none : select p budget cap = none ↔
    ¬ ∃ us : List T, us ⊆ p.pool ∧ Sufficient p ⟨0⟩ us ∧ us.length ≤ budget := by
  rw [← feasible_iff]
  unfold select
  split
  · rename_i base
    obtain ⟨_, valid, _⟩ := highest_spec _ (downward p) 0 cap.magnitude (Nat.zero_le _) base
    obtain ⟨ws, sub, sep, _⟩ := (search_iff _ _).mp valid
    simp only [Option.map_eq_none_iff, none_iff]
    constructor
    · rintro ⟨h, mh, miss⟩ _
      obtain ⟨t, mt, hit⟩ := sep h mh
      exact Bool.noConfusion ((miss t (sub mt)).symm.trans hit)
    · exact fun no => False.elim (no base)
  · simp_all

end PropertyKindCalculus.Uncertainty.RobustConformance

end Blanket
