/-
# Deriving a minimum set of conformance tests

Given the alternatives to exclude and the observations an instrument permits,
which observations suffice? A test detects a rival if the model predicts a
reading different from the reference. The result is relative to these rivals,
these observations and unit cost per observation.

Search by increasing length. Each branch must detect the first remaining
rival. Discard all rivals that the chosen test also detects. This is an
exact search for small catalogues and can take exponential time.
-/

module

@[expose] public section Blanket

namespace PropertyKindCalculus.Conformance

variable {H T : Type} (detects : H → T → Bool) (pool : List T)

/-- Every rival has a witness in the suite. -/
def Separates (rivals : List H) (suite : List T) : Prop :=
  ∀ h ∈ rivals, ∃ t ∈ suite, detects h t = true

/-- Look for a suite with at most the given number of readings. -/
def search : Nat → List H → Option (List T)
  | _, [] => some []
  | 0, _ :: _ => none
  | k + 1, h :: hs => pool.findSome? fun t =>
      if detects h t then
        (search k (hs.filter fun r => !detects r t)).map (t :: ·)
      else none

private theorem sound {k : Nat} {hs : List H} {ts : List T}
    (found : search detects pool k hs = some ts) :
    ts ⊆ pool ∧ Separates detects hs ts ∧ ts.length ≤ k := by
  induction k generalizing hs ts with
  | zero =>
    cases hs with
    | nil => simp [search] at found; subst ts; simp [Separates]
    | cons => simp [search] at found
  | succ k ih =>
    cases hs with
    | nil => simp [search] at found; subst ts; simp [Separates]
    | cons h hs =>
      rw [search] at found
      obtain ⟨l, t, r, eq, hit, _⟩ := List.findSome?_eq_some_iff.mp found
      split at hit
      · rename_i yes
        obtain ⟨us, ok, rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨sub, sep, size⟩ := ih ok
        refine ⟨List.cons_subset.mpr ⟨by rw [eq]; simp, sub⟩, ?_, Nat.succ_le_succ size⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨t, by simp, yes⟩
        by_cases d : detects a t
        · exact ⟨t, by simp, d⟩
        obtain ⟨u, hu, e⟩ := sep a (by simp [ha, d])
        exact ⟨u, List.mem_cons_of_mem _ hu, e⟩
      · contradiction

private theorem complete {k : Nat} {hs : List H} {ts : List T}
    (sub : ts ⊆ pool) (sep : Separates detects hs ts) (size : ts.length ≤ k) :
    (search detects pool k hs).isSome := by
  induction k generalizing hs ts with
  | zero =>
    cases hs with
    | nil => simp [search]
    | cons h hs =>
      have empty : ts = [] := by simpa using size
      obtain ⟨t, ht, _⟩ := sep h (by simp)
      simp [empty] at ht
  | succ k ih =>
    cases hs with
    | nil => simp [search]
    | cons h hs =>
      obtain ⟨t, ht, d⟩ := sep h (by simp)
      rw [search, List.findSome?_isSome_iff]
      refine ⟨t, sub ht, ?_⟩
      simp [d]
      -- Any solution has a test for the first rival. Remove that occurrence.
      obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ht
      apply ih (ts := l ++ r)
      · exact List.Subset.trans ((List.Sublist.refl r).cons t |>.append_left l).subset sub
      · intro a ha
        obtain ⟨m, no⟩ := List.mem_filter.mp ha
        obtain ⟨u, hu, e⟩ := sep a (List.mem_cons_of_mem _ m)
        have ne : u ≠ t := by intro eq; subst u; simp [e] at no
        exact ⟨u, by simpa [ne] using hu, e⟩
      · simp at size ⊢
        omega

/-- A failed bounded search rules out every suite within that budget. -/
theorem search_iff {k : Nat} {hs : List H} :
    (search detects pool k hs).isSome ↔
      ∃ ts, ts ⊆ pool ∧ Separates detects hs ts ∧ ts.length ≤ k := by
  constructor
  · intro ok
    obtain ⟨ts, found⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨ts, sound _ _ found⟩
  · rintro ⟨ts, sub, sep, size⟩
    exact complete _ _ sub sep size

/-- Return a shortest suite, or none if some rival escapes every allowed test.
An empty suite succeeds exactly when there are no rivals. -/
def synthesize (rivals : List H) : Option (List T) :=
  if rivals.all (fun h => pool.any (detects h)) then
    (List.range (pool.length + 1)).findSome? fun k => search detects pool k rivals
  else none

variable {detects pool} {hs : List H} {ts : List T}

/-- The returned suite is allowed, sufficient and of minimum cardinality. -/
theorem minimum (found : synthesize detects pool hs = some ts) :
    ts ⊆ pool ∧ Separates detects hs ts ∧
    ∀ us : List T, us ⊆ pool → Separates detects hs us → ts.length ≤ us.length := by
  unfold synthesize at found
  split at found
  case isFalse => contradiction
  obtain ⟨l, k, r, eq, ok, earlier⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨sub, sep, size⟩ := sound _ _ ok
  refine ⟨sub, sep, ?_⟩
  intro us allowed enough
  apply Nat.le_trans size
  apply Nat.le_of_not_gt
  intro lt
  have km : k ∈ List.range (pool.length + 1) := by rw [eq]; simp
  have um : us.length ∈ List.range (pool.length + 1) :=
    List.mem_range.mpr (Nat.lt_trans lt (List.mem_range.mp km))
  have sorted : (l ++ k :: r).Pairwise (· < ·) := eq ▸ List.pairwise_lt_range
  have occurs : us.length ∈ l := by
    rw [eq] at um
    rcases List.mem_append.mp um with h | h
    · exact h
    rcases List.mem_cons.mp h with e | h
    · omega
    have := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 us.length h
    omega
  have yes := complete _ _ allowed enough (Nat.le_refl _)
  rw [earlier _ occurs] at yes
  contradiction

/-- Failure exhibits a limitation of the observations, even with no size limit. -/
theorem none_iff : synthesize detects pool hs = none ↔ ∃ h ∈ hs, ∀ t ∈ pool, detects h t = false := by
  have all : hs.all (fun h => pool.any (detects h)) = true ↔ Separates detects hs pool := by
    simp [List.all_eq_true, List.any_eq_true, Separates]
  unfold synthesize
  split
  · rename_i sep
    have sep := all.mp sep
    have ok := complete _ _ (List.Subset.refl pool) sep (Nat.le_refl _)
    rw [List.findSome?_eq_none_iff]
    constructor
    · intro fail
      rw [fail pool.length (by simp)] at ok
      contradiction
    · rintro ⟨h, m, miss⟩
      obtain ⟨t, ht, d⟩ := sep h m
      exact Bool.noConfusion (d.symm.trans (miss t ht))
  · rename_i no
    simp [all, Separates] at no
    exact iff_of_true rfl no

variable {Y : Type} [DecidableEq Y]

/-- Derive tests directly from predicted readings. The reference may be
included in the catalogue. Only alternatives with the wrong result for
the requested decision must be excluded. -/
def plan {D : Type} [DecidableEq D] (read : H → T → Y) (decision : H → D)
    (ref : H) (models : List H) (allowed : List T) : Option (List T) :=
  synthesize (fun h t => decide (read h t ≠ read ref t)) allowed
    (models.filter fun h => decide (decision h ≠ decision ref))

variable {D : Type} [DecidableEq D] {read : H → T → Y} {decision : H → D} {ref : H}

/-- Every listed model passing the readings gives the required result. -/
def Sufficient (read : H → T → Y) (decision : H → D) (ref : H)
    (models : List H) (suite : List T) : Prop :=
  ∀ h ∈ models, (∀ t ∈ suite, read h t = read ref t) → decision h = decision ref

private theorem sufficient_iff :
    Sufficient read decision ref hs ts ↔
    Separates (fun h t => decide (read h t ≠ read ref t))
      (hs.filter fun h => decide (decision h ≠ decision ref)) ts := by
  simp only [Sufficient, Separates, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ok h ⟨m, wrong⟩
    by_cases hit : ts.any (fun t => decide (read h t ≠ read ref t))
    · simpa [List.any_eq_true] using hit
    · simp [List.any_eq_true] at hit
      exact False.elim (wrong (ok h m hit))
  · intro sep h m pass
    apply Decidable.byContradiction
    intro wrong
    obtain ⟨t, mt, diff⟩ := sep h ⟨m, wrong⟩
    exact diff (pass t mt)

/-- No shorter list of permitted observations suffices for the decision. -/
theorem plan_some (found : plan read decision ref hs pool = some ts) :
    ts ⊆ pool ∧ Sufficient read decision ref hs ts ∧
    ∀ us : List T, us ⊆ pool → Sufficient read decision ref hs us → ts.length ≤ us.length := by
  simp only [sufficient_iff]
  exact minimum found

/-- A failed plan means some listed model agrees on everything observable
and still changes the requested decision. -/
theorem plan_none : plan read decision ref hs pool = none ↔
    ∃ h ∈ hs, decision h ≠ decision ref ∧ ∀ t ∈ pool, read h t = read ref t := by
  simp [plan, none_iff, and_assoc]

end PropertyKindCalculus.Conformance

end Blanket
