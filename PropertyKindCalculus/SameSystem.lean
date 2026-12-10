/-
# The bearer of a quantity, and the same-system rule

A formula over quantities has operands, and each operand is a quantity *of* something: its
**bearer**. Object-gated arithmetic (`IndividualQuantity`) already refuses to add the mass of
one object to the mass of another. This module is the same question asked of a *model*: a
SysML model states a formula over features of parts, and the check has to say whether those
features are quantities of one system — without the object in a type to do the refusing.

**Three verdicts, and none of them silent.** The operands are of the same system (accepted);
they are of different systems (rejected, naming each operand with its bearer); or the model
does not say (`cannotAdjudicate`). The third is a verdict and not a default: a model whose
parts are not individuals does not say whether two of them are one thing or two, and a
quantity that crosses an interface is not its receiver's merely by arriving there. Reading
either as "the same" would accept the formulas this rule exists to catch.

**What makes two bearers one system.** Not structure. A part that owns or references another
is a carving of something, and a carving unites without unifying — "physical structure
unites; while metaphysical structure unifies … But wholes are not always unities" (Marmodoro,
*Whole, but not One*, 2018, §3; `Mereology.lean`, `Composite.lean`). What makes the many one
is the declaration of a whole under a sort of system, which is what `Composite σ P` is in
the object layer and what a `SystemDecl` is here: a sort, a whole and its parts, stated once
by the model. Two bearers are of one system exactly when one declaration holds them both
(`SystemDecl.locate` is where each sits in the `Composite`). The same parts under two sorts
are two systems, so a verdict names the sort it was reached under.

**What needs no system.** A sum of operands of an extensive kind is a total over a carving,
and the extensivity law is quantified over every carving (`extensive_additive`). The total
mass of two telescopes is a quantity of the two telescopes, whatever they are or are not a
system of; `adjudicate` accepts it as an aggregation before it looks at a bearer.
-/

module

public import PropertyKindCalculus.Composite

@[expose] public section Interface

namespace PropertyKindCalculus.SameSystem

/-- **Whose quantity an operand is**, as far as a model says.

`individual` and `usage` both name a part; they differ in what the name settles. Two
individuals with different names are two things. Two usages with different names may be two
things or one, and the model has not said which. -/
inductive Bearer where
  /-- A part declared as an individual: one thing, distinct from every other individual. -/
  | individual (name : String)
  /-- A part that is not an individual. Operands reached through the same usage have the
  same bearer; operands reached through two usages are not thereby of two. -/
  | usage (name : String)
  /-- No bearer: the reason the model gives none (a quantity that crosses an interface with
  no bearer stated or propagated, a feature of no part). -/
  | unknown (why : String)
deriving DecidableEq, Repr, Inhabited

/-- The name a bearer is known by, if it has one. -/
def Bearer.name? : Bearer → Option String
  | .individual n | .usage n => some n
  | .unknown _ => none

/-- Is the bearer an individual? -/
def Bearer.isIndividual : Bearer → Bool
  | .individual _ => true
  | _ => false

/-- An operand of a formula: how the model reaches it, and its bearer. -/
structure Operand where
  /-- The operand as the model writes it (`southObservatory.rawCounts`). -/
  path : String
  /-- Whose quantity it is. -/
  bearer : Bearer
deriving DecidableEq, Repr, Inhabited

/-- **A system declared as one**: a whole and its parts under a sort of system. The model's
statement of a `Composite`; owning or referencing between parts is not one. -/
structure SystemDecl where
  /-- The name of the declaration. -/
  name : String
  /-- The sort of system the parts make a whole under. -/
  sort : SortOfSystem
  /-- The whole. -/
  whole : String
  /-- The parts, as listed: nothing is added from the model's structure. -/
  parts : List String
deriving DecidableEq, Repr

/-- **Where a bearer sits in a declared system**: the whole, one of its parts, or nowhere.
The bridge to the object layer: a `SystemDecl` is a `Composite` over the names of its
parts. -/
def SystemDecl.locate (s : SystemDecl) (b : String) : Option (Composite s.sort String) :=
  if b = s.whole then some .whole
  else if b ∈ s.parts then some (.part b)
  else none

/-- Does the system hold the bearer, as its whole or as a part? -/
def SystemDecl.holds (s : SystemDecl) (b : String) : Bool := (s.locate b).isSome

/-- **The verdict on a formula.** Three outcomes; the accepted one says on what ground. -/
inductive Verdict where
  /-- Accepted: every operand has this one bearer. -/
  | sameBearer (bearer : String)
  /-- Accepted: the bearers differ, and one declared system holds them all. -/
  | sameSystem (system : String) (sort : String)
  /-- Accepted: a sum of operands of an extensive kind, which is a total over any carving. -/
  | aggregation
  /-- Rejected: individuals that no declared system holds together, each operand with its
  bearer. -/
  | different (operands : List (String × String))
  /-- Not decided: what the model does not say, as the subject (an operand, a bearer) and
  what is missing about it. -/
  | cannotAdjudicate (why : List (String × String))
deriving DecidableEq, Repr, Inhabited

/-- Is the formula accepted? Only a positive ground accepts; `cannotAdjudicate` does not. -/
def Verdict.accepted : Verdict → Bool
  | .sameBearer _ | .sameSystem _ _ | .aggregation => true
  | .different _ | .cannotAdjudicate _ => false

/-- The distinct names among the operands' bearers, in order of first appearance. -/
def bearerNames (ops : List Operand) : List String :=
  (ops.filterMap (·.bearer.name?)).eraseDups

/-- What the model fails to say about operands whose bearer is unknown. -/
def unknowns (ops : List Operand) : List (String × String) :=
  ops.filterMap fun o => match o.bearer with
    | .unknown why => some (o.path, why)
    | _ => none

/-- What the model fails to say about operands whose bearer is not an individual. -/
def notIndividuals (ops : List Operand) : List (String × String) :=
  (ops.filterMap fun o => match o.bearer with
    | .usage n => some (n, "is not an individual")
    | _ => none).eraseDups

/-- **The same-system rule.** In order:

1. a sum of an extensive kind is accepted, whatever its bearers;
2. an operand with no bearer leaves the formula undecided;
3. one bearer is the same bearer, individual or not;
4. several bearers that one declared system holds are of the same system;
5. several individuals that no system holds are different;
6. otherwise some bearer is not an individual, and the model has not said whether it is the
   same thing as the others. -/
def adjudicate (systems : List SystemDecl) (extensiveSum : Bool) (ops : List Operand) : Verdict :=
  if extensiveSum then .aggregation
  else match unknowns ops with
    | w :: ws => .cannotAdjudicate (w :: ws)
    | [] =>
      match bearerNames ops with
      | [] => .cannotAdjudicate [("the formula", "has no operand with a bearer")]
      | [b] => .sameBearer b
      | bs =>
        match systems.find? fun s => bs.all s.holds with
        | some s => .sameSystem s.name s.sort.id
        | none =>
          if ops.all (·.bearer.isIndividual) then .different (ops.map fun o => (o.path, (o.bearer.name?).getD ""))
          else .cannotAdjudicate (notIndividuals ops)

/-! ## Whose quantity a feature is

The bearer of an operand is not read off the operand alone. A feature a part owns outright is
that part's. A feature that **crosses an interface** — a directed feature of a port, the
payload of a flow, a feature bound across a connection — is where a quantity arrives or
leaves, and the part it is reached through is its carrier, not thereby its bearer. Its bearer
is the one the model states for it, or the one a flow, binding or connection brings from a
feature whose bearer is settled; failing both it has none. -/

/-- **A feature of the model as the rule sees it**: its path, the part it is reached
through, whether it crosses an interface, and the bearer the model states for it, if any. -/
structure Site where
  /-- The feature as the model reaches it (`processor.feed.counts`). -/
  path : String
  /-- The part the feature is reached through. -/
  owner : Bearer
  /-- Does the feature cross an interface? Then `owner` only carries it. -/
  crossing : Bool
  /-- The bearer the model states for the feature, overriding every default. -/
  stated : Option Bearer := none
deriving DecidableEq, Repr, Inhabited

/-- **The bearer a feature has of itself**, with no propagation: the stated one; else the
owner, unless the feature crosses an interface or has no owner to be the bearer (a feature of
no part: a binding may still bring it one). -/
def Site.settled (s : Site) : Option Bearer :=
  match s.stated with
  | some b => some b
  | none => if s.crossing || s.owner.name?.isNone then none else some s.owner

/-- The features one link away: a flow, a binding and a connection all relate two features,
and a bearer travels either way along them to the end that has none. -/
def neighbors (links : List (String × String)) (p : String) : List String :=
  links.filterMap fun (a, b) => if a = p then some b else if b = p then some a else none

/-- **The bearers that reach a feature**: breadth first from the feature, going on through
the features that only carry and stopping at the first distance where a bearer is settled.
The nearest bearers are the answer: one found farther off, along a longer branch, is hidden
by them and is not weighed against them. -/
def reach (sites : List Site) (links : List (String × String)) :
    Nat → List String → List String → List Bearer
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | fuel + 1, frontier, visited =>
    let fresh := (frontier.filter fun p => !visited.contains p).eraseDups
    let here := fresh.map fun p => (p, (sites.find? (·.path = p)).bind Site.settled)
    let found := here.filterMap (·.2)
    let carried := here.filterMap fun (p, b) => if b.isNone then some p else none
    if found.isEmpty then reach sites links fuel (carried.flatMap (neighbors links)) (visited ++ fresh)
    else found

/-- **The bearer of a feature**: its own if it has one, else the nearest one propagated to it.
Two different bearers arriving from the same distance are no bearer: the model contradicts itself, and the rule does
not pick. -/
def bearerOf (sites : List Site) (links : List (String × String)) (path : String) : Bearer :=
  match (reach sites links (links.length + 1) [path] []).eraseDups with
  | [] =>
    -- a feature of no part that nothing reaches keeps why it has no owner
    match sites.find? (·.path = path) with
    | some ⟨_, .unknown why, false, none⟩ => .unknown why
    | _ => .unknown "crosses an interface, and no bearer is stated for it or propagated to it"
  | [b] => b
  | _ => .unknown "is reached by different bearers through its flows, bindings and connections"

/-- A formula of the model: its name, whether it is a sum of operands of an extensive kind,
and the paths of its operands. -/
structure Formula where
  /-- The name of the feature the formula gives a value to. -/
  name : String
  /-- Is the formula a sum whose operands are all of an extensive kind? -/
  extensiveSum : Bool
  /-- Its operands, as the model reaches them. -/
  operands : List String
deriving DecidableEq, Repr, Inhabited

/-- **The verdict on a formula of a model**: each operand's bearer found by `bearerOf`, and
the operands adjudicated together. -/
def check (systems : List SystemDecl) (sites : List Site) (links : List (String × String))
    (f : Formula) : Verdict :=
  adjudicate systems f.extensiveSum (f.operands.map fun p => ⟨p, bearerOf sites links p⟩)

/-- The outcome, as a report names it: one of three words. -/
def Verdict.label : Verdict → String
  | .sameBearer _ | .sameSystem _ _ | .aggregation => "accepted"
  | .different _ => "rejected"
  | .cannotAdjudicate _ => "cannot adjudicate"

/-- The ground of the verdict: the bearer or system that accepts, the operands that differ,
or what the model does not say. -/
def Verdict.ground : Verdict → String
  | .sameBearer b => s!"same bearer {b}"
  | .sameSystem s sort => s!"same system {s} (sort \"{sort}\")"
  | .aggregation => "aggregation of an extensive kind"
  | .different ops =>
    "different bearers: " ++ "; ".intercalate (ops.map fun (p, b) => s!"{p} is of {b}")
  | .cannotAdjudicate why => "; ".intercalate (why.map fun (subject, missing) => s!"{subject} {missing}")

/-- The verdict in one line, as a report prints it. -/
def Verdict.render (v : Verdict) : String := v.label ++ ": " ++ v.ground

/-! ## Laws -/

/-- The whole of a declared system is its `Composite`'s whole. -/
theorem SystemDecl.locate_whole (s : SystemDecl) : s.locate s.whole = some .whole := by
  simp [SystemDecl.locate]

/-- A listed part that is not the whole sits in the `Composite` as that part. -/
theorem SystemDecl.locate_part (s : SystemDecl) {b : String} (hb : b ∈ s.parts) (hw : b ≠ s.whole) :
    s.locate b = some (.part b) := by
  simp [SystemDecl.locate, hb, hw]

/-- A system holds exactly its whole and its listed parts: nothing reaches it by structure. -/
theorem SystemDecl.holds_iff (s : SystemDecl) (b : String) :
    s.holds b = true ↔ b = s.whole ∨ b ∈ s.parts := by
  unfold SystemDecl.holds SystemDecl.locate
  by_cases hw : b = s.whole
  · simp [hw]
  · by_cases hp : b ∈ s.parts <;> simp [hw, hp]

/-- **An extensive sum needs no system**: it is accepted over any operands. -/
theorem adjudicate_extensive (systems : List SystemDecl) (ops : List Operand) :
    adjudicate systems true ops = .aggregation := rfl

/-- **Never silently accepted**: a formula with an operand whose bearer is unknown is not
accepted unless it is an extensive sum, whatever systems are declared. -/
theorem not_accepted_of_unknown (systems : List SystemDecl) (ops : List Operand)
    (h : unknowns ops ≠ []) : (adjudicate systems false ops).accepted = false := by
  unfold adjudicate
  cases hu : unknowns ops with
  | nil => exact absurd hu h
  | cons w ws => rfl

/-- A rejection names every operand of the formula, each with its bearer. -/
theorem different_names_operands (systems : List SystemDecl) (ops : List Operand)
    (named : List (String × String)) (h : adjudicate systems false ops = .different named) :
    named.map (·.1) = ops.map (·.path) := by
  unfold adjudicate at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h; simp [List.map_map, Function.comp_def]
          · cases h

/-- Without a declared system, two individuals are never accepted as one. -/
theorem two_individuals_different (a b pa pb : String) (h : a ≠ b) :
    adjudicate [] false [⟨pa, .individual a⟩, ⟨pb, .individual b⟩] = .different [(pa, a), (pb, b)] := by
  have hba : (b == a) = false := by simpa using fun e => h e.symm
  simp [adjudicate, unknowns, bearerNames, Bearer.name?, Bearer.isIndividual, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop, hba]

/-- Nothing reaches from no feature. -/
theorem reach_nil (sites : List Site) (links : List (String × String)) (fuel : Nat)
    (visited : List String) : reach sites links fuel [] visited = [] := by
  cases fuel <;> simp [reach]

/-- **The nearest bearer hides a farther one**: a carrier one link from a settled feature has
that feature's bearer, whatever a longer branch would bring. -/
theorem bearerOf_nearest :
    bearerOf
      [⟨"c", .usage "p", true, none⟩, ⟨"d", .usage "p", true, none⟩,
       ⟨"near", .individual "a", false, none⟩, ⟨"far", .individual "b", false, none⟩]
      [("near", "c"), ("c", "d"), ("d", "far")] "c" = .individual "a" := by decide

/-- **The search reaches as far as the links go**: a bearer as many links away as the model
has links is found, the search's first step being the feature itself. -/
theorem bearerOf_farthest :
    bearerOf
      [⟨"c", .usage "p", true, none⟩, ⟨"d", .usage "p", true, none⟩, ⟨"far", .individual "b", false, none⟩]
      [("c", "d"), ("d", "far")] "c" = .individual "b" := by decide

/-- **A cycle of links ends the search**: carriers linked in a ring, with no bearer among
them, have none, and the bearer one of them is linked to is still found. -/
theorem bearerOf_cycle :
    bearerOf [⟨"c", .usage "p", true, none⟩, ⟨"d", .usage "p", true, none⟩, ⟨"e", .usage "p", true, none⟩]
        [("c", "d"), ("d", "e"), ("e", "c")] "c"
      = .unknown "crosses an interface, and no bearer is stated for it or propagated to it"
    ∧ bearerOf
        [⟨"c", .usage "p", true, none⟩, ⟨"d", .usage "p", true, none⟩, ⟨"e", .usage "p", true, none⟩,
         ⟨"far", .individual "b", false, none⟩]
        [("c", "d"), ("d", "e"), ("e", "c"), ("e", "far")] "c" = .individual "b" := by decide

/-- **A stated bearer wins**, whatever the feature's owner and whether or not it crosses. -/
theorem bearerOf_stated (sites : List Site) (links : List (String × String)) (s : Site) (b : Bearer)
    (hs : sites.find? (·.path = s.path) = some s) (hb : s.stated = some b) :
    bearerOf sites links s.path = b := by
  simp [bearerOf, reach, reach_nil, hs, Site.settled, hb, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- **The default**: a feature of a part that does not cross an interface, with no stated
bearer, is its owner's. -/
theorem bearerOf_owned (sites : List Site) (links : List (String × String)) (s : Site)
    (hs : sites.find? (·.path = s.path) = some s) (hb : s.stated = none) (hc : s.crossing = false)
    (ho : s.owner.name?.isSome) :
    bearerOf sites links s.path = s.owner := by
  have : s.owner.name?.isNone = false := by cases h : s.owner.name? <;> simp_all
  simp [bearerOf, reach, reach_nil, hs, Site.settled, hb, hc, this, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- **A feature of no part takes the bearer a binding brings it**: it has no owner to be its
bearer, so the feature it is bound to supplies one. -/
theorem bearerOf_unowned_bound :
    bearerOf
      [⟨"loose", .unknown "is a feature of no part", false, none⟩, ⟨"d.gain", .individual "d", false, none⟩]
      [("loose", "d.gain")] "loose" = .individual "d" := by decide

/-- **A feature of no part that nothing reaches** keeps the reason it has no bearer. -/
theorem bearerOf_unowned_unlinked :
    bearerOf [⟨"loose", .unknown "is a feature of no part", false, none⟩] [] "loose"
      = .unknown "is a feature of no part" := by decide

/-- **A crossing feature is not its carrier's**: with no stated bearer and no link, it has
no bearer, whoever owns the port. -/
theorem bearerOf_crossing_unlinked (sites : List Site) (s : Site)
    (hs : sites.find? (·.path = s.path) = some s) (hb : s.stated = none) (hc : s.crossing = true) :
    (bearerOf sites [] s.path).name? = none := by
  simp [bearerOf, reach, reach_nil, hs, Site.settled, hb, hc, neighbors, List.eraseDups, List.eraseDupsBy,
    List.eraseDupsBy.loop]
  split <;> rfl

/-- A report says "accepted" exactly when the verdict accepts. -/
theorem label_accepted (v : Verdict) : v.label = "accepted" ↔ v.accepted = true := by
  cases v <;> simp [Verdict.label, Verdict.accepted]

/-- A report line begins with the outcome. -/
theorem render_eq (v : Verdict) : v.render = v.label ++ ": " ++ v.ground := rfl

end PropertyKindCalculus.SameSystem

end Interface
