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

/-! ## What the rule speaks of

Each name the rule handles is of one sort of thing, and has its own type: a part is not
named where a feature is reached, nor a system where a formula is. -/

/-- **The name of a part of the model**, as the model names its parts (`southObservatory`;
`rack1.sensor` for a part a usage inherits). -/
structure PartName where
  /-- The name, relative to the model's package. -/
  name : String
deriving DecidableEq, Repr, Inhabited

instance : ToString PartName := ⟨(·.name)⟩

/-- **A feature as the model reaches it**: the path from a part of the model to the feature
(`southObservatory.rawCounts`, `processor.feed.counts`). -/
structure FeaturePath where
  /-- The path, relative to the model's package. -/
  path : String
deriving DecidableEq, Repr, Inhabited

instance : ToString FeaturePath := ⟨(·.path)⟩

/-- **The name of a declared system** (`southSystem`). -/
structure SystemName where
  /-- The name, relative to the model's package. -/
  name : String
deriving DecidableEq, Repr, Inhabited

instance : ToString SystemName := ⟨(·.name)⟩

/-- **The name of a formula**: the feature the formula gives a value to. -/
structure FormulaName where
  /-- The name, relative to the model's package. -/
  name : String
deriving DecidableEq, Repr, Inhabited

instance : ToString FormulaName := ⟨(·.name)⟩

/-- **Why a feature has no bearer.** -/
inductive NoBearer where
  /-- The feature is a feature of no part, and nothing brings it a bearer. -/
  | noPart
  /-- The feature crosses an interface, and no bearer is stated for it or propagated to it. -/
  | unpropagated
  /-- Different bearers reach the feature through its flows, bindings and connections. -/
  | contradicted
  /-- The model states the feature of different bearers. -/
  | statedOf (bearers : List PartName)
deriving DecidableEq, Repr, Inhabited

/-- The reason, as a report words it after the feature it is about. -/
def NoBearer.describe : NoBearer → String
  | .noPart => "is a feature of no part"
  | .unpropagated => "crosses an interface, and no bearer is stated for it or propagated to it"
  | .contradicted => "is reached by different bearers through its flows, bindings and connections"
  | .statedOf bs => s!"is stated of different bearers ({", ".intercalate (bs.map (·.name))})"

/-- **Whose quantity an operand is**, as far as a model says.

`individual` and `usage` both name a part; they differ in what the name settles. Two
individuals with different names are two things. Two usages with different names may be two
things or one, and the model has not said which. -/
inductive Bearer where
  /-- A part declared as an individual: one thing, distinct from every other individual. -/
  | individual (part : PartName)
  /-- A part that is not an individual. Operands reached through the same usage have the
  same bearer; operands reached through two usages are not thereby of two. -/
  | usage (part : PartName)
  /-- No bearer, and why the model gives none. -/
  | unknown (why : NoBearer)
deriving DecidableEq, Repr, Inhabited

/-- The part a bearer is, if it is one. -/
def Bearer.part? : Bearer → Option PartName
  | .individual n | .usage n => some n
  | .unknown _ => none

/-- The individual a bearer is, if it is one. -/
def Bearer.individual? : Bearer → Option PartName
  | .individual n => some n
  | _ => none

/-- An operand of a formula: how the model reaches it, and its bearer. -/
structure Operand where
  /-- The operand as the model writes it (`southObservatory.rawCounts`). -/
  path : FeaturePath
  /-- Whose quantity it is. -/
  bearer : Bearer
deriving DecidableEq, Repr, Inhabited

/-- **A system declared as one**: a whole and its parts under a sort of system. The model's
statement of a `Composite`; owning or referencing between parts is not one. -/
structure SystemDecl where
  /-- The name of the declaration. -/
  name : SystemName
  /-- The sort of system the parts make a whole under. -/
  sort : SortOfSystem
  /-- The whole. -/
  whole : PartName
  /-- The parts, as listed: nothing is added from the model's structure. -/
  parts : List PartName
deriving DecidableEq, Repr

/-- **Where a bearer sits in a declared system**: the whole, one of its parts, or nowhere.
The bridge to the object layer: a `SystemDecl` is a `Composite` over the names of its
parts. A system holds a bearer exactly when it sits somewhere in it. -/
def SystemDecl.locate (s : SystemDecl) (b : PartName) : Option (Composite s.sort PartName) :=
  if b = s.whole then some .whole
  else if b ∈ s.parts then some (.part b)
  else none

/-- An operand of a rejected formula, with the individual it is a quantity of. -/
structure Borne where
  /-- The operand as the model writes it. -/
  path : FeaturePath
  /-- The individual that bears it. -/
  part : PartName
deriving DecidableEq, Repr, Inhabited

/-- **What a model does not say**, that leaves a formula undecided. -/
inductive Gap where
  /-- An operand has no bearer. -/
  | noBearer (path : FeaturePath) (why : NoBearer)
  /-- A bearer is not an individual: the model does not say it is another thing than the
  other bearers. -/
  | notIndividual (part : PartName)
  /-- The formula has no operand with a bearer. -/
  | noOperand
deriving DecidableEq, Repr, Inhabited

/-- The gap, as a report words it. -/
def Gap.describe : Gap → String
  | .noBearer p why => s!"{p} {why.describe}"
  | .notIndividual n => s!"{n} is not an individual"
  | .noOperand => "the formula has no operand with a bearer"

/-- **The verdict on a formula.** Three outcomes; the accepted one says on what ground. -/
inductive Verdict where
  /-- Accepted: every operand has this one bearer. -/
  | sameBearer (bearer : PartName)
  /-- Accepted: the bearers differ, and one declared system holds them all. -/
  | sameSystem (system : SystemName) (sort : SortOfSystem)
  /-- Accepted: a sum of operands of an extensive kind, which is a total over any carving. -/
  | aggregation
  /-- Rejected: individuals that no declared system holds together, each operand with its
  bearer. -/
  | different (operands : List Borne)
  /-- Not decided: what the model does not say. -/
  | cannotAdjudicate (why : List Gap)
deriving DecidableEq, Repr, Inhabited

/-- **The three outcomes of the rule.** -/
inductive Outcome where
  /-- The operands are of one bearer or one system, or the formula is an extensive sum. -/
  | accepted
  /-- The operands are of different systems. -/
  | rejected
  /-- The model does not say. -/
  | undecided
deriving DecidableEq, Repr, Inhabited

/-- The outcome of a verdict. Only a positive ground accepts; `cannotAdjudicate` does not. -/
def Verdict.outcome : Verdict → Outcome
  | .sameBearer _ | .sameSystem _ _ | .aggregation => .accepted
  | .different _ => .rejected
  | .cannotAdjudicate _ => .undecided

/-- **Is a formula a sum of operands of one extensive kind?** -/
inductive Summation where
  /-- Nothing but additions, over operands of one kind a module classes extensive. -/
  | ofExtensiveKind
  /-- Anything else. -/
  | other
deriving DecidableEq, Repr, Inhabited

/-- The distinct parts among the operands' bearers, in order of first appearance. -/
def bearerParts (ops : List Operand) : List PartName :=
  (ops.filterMap (·.bearer.part?)).eraseDups

/-- What the model fails to say about operands whose bearer is unknown. -/
def unknowns (ops : List Operand) : List Gap :=
  ops.filterMap fun o => match o.bearer with
    | .unknown why => some (.noBearer o.path why)
    | _ => none

/-- What the model fails to say about operands whose bearer is not an individual. -/
def notIndividuals (ops : List Operand) : List Gap :=
  (ops.filterMap fun o => match o.bearer with
    | .usage n => some (.notIndividual n)
    | _ => none).eraseDups

/-- The operands with the individuals that bear them, if every bearer is an individual. -/
def borne : List Operand → Option (List Borne)
  | [] => some []
  | o :: os => match o.bearer.individual?, borne os with
    | some n, some rest => some (⟨o.path, n⟩ :: rest)
    | _, _ => none

/-- **The same-system rule.** In order:

1. a sum of an extensive kind is accepted, whatever its bearers;
2. an operand with no bearer leaves the formula undecided;
3. one bearer is the same bearer, individual or not;
4. several bearers that one declared system holds are of the same system;
5. several individuals that no system holds are different;
6. otherwise some bearer is not an individual, and the model has not said whether it is the
   same thing as the others. -/
def adjudicate (systems : List SystemDecl) (sum : Summation) (ops : List Operand) : Verdict :=
  match sum with
  | .ofExtensiveKind => .aggregation
  | .other =>
    match unknowns ops with
    | w :: ws => .cannotAdjudicate (w :: ws)
    | [] =>
      match bearerParts ops with
      | [] => .cannotAdjudicate [.noOperand]
      | [b] => .sameBearer b
      | bs =>
        match systems.find? fun s => bs.all fun b => (s.locate b).isSome with
        | some s => .sameSystem s.name s.sort
        | none =>
          match borne ops with
          | some named => .different named
          | none => .cannotAdjudicate (notIndividuals ops)

/-! ## Whose quantity a feature is

The bearer of an operand is not read off the operand alone. A feature a part owns outright is
that part's. A feature that **crosses an interface** — a directed feature of a port, the
payload of a flow, a feature bound across a connection — is where a quantity arrives or
leaves, and the part it is reached through is its carrier, not thereby its bearer. Its bearer
is the one the model states for it, or the one a flow, binding or connection brings from a
feature whose bearer is settled; failing both it has none. -/

/-- **Does a feature cross an interface?** -/
inductive Crossing where
  /-- The feature stays with the part it is reached through. -/
  | stays
  /-- The feature crosses an interface: the part it is reached through only carries it. -/
  | crosses
deriving DecidableEq, Repr, Inhabited

/-- **A feature of the model as the rule sees it**: its path, the part it is reached
through, whether it crosses an interface, and the bearer the model states for it, if any. -/
structure Site where
  /-- The feature as the model reaches it (`processor.feed.counts`). -/
  path : FeaturePath
  /-- The part the feature is reached through. -/
  owner : Bearer
  /-- Whether the feature crosses an interface. Then `owner` only carries it. -/
  crossing : Crossing
  /-- The bearer the model states for the feature, overriding every default. -/
  stated : Option Bearer := none
deriving DecidableEq, Repr, Inhabited

/-- **The bearer a feature has of itself**, with no propagation: the stated one; else the
owner, unless the feature crosses an interface or has no owner to be the bearer (a feature of
no part: a binding may still bring it one). -/
def Site.settled (s : Site) : Option Bearer :=
  match s.stated with
  | some b => some b
  | none =>
    match s.crossing, s.owner with
    | .crosses, _ | .stays, .unknown _ => none
    | .stays, owner => some owner

/-- **Two features a flow, a binding or a connection relates.** -/
structure Link where
  /-- The source end. -/
  source : FeaturePath
  /-- The target end. -/
  target : FeaturePath
deriving DecidableEq, Repr, Inhabited

/-- The features one link away: a flow, a binding and a connection all relate two features,
and a bearer travels either way along them to the end that has none. -/
def neighbors (links : List Link) (p : FeaturePath) : List FeaturePath :=
  links.filterMap fun l => if l.source = p then some l.target else if l.target = p then some l.source else none

/-- **The bearers that reach a feature**: breadth first from the feature, going on through
the features that only carry and stopping at the first distance where a bearer is settled.
The nearest bearers are the answer: one found farther off, along a longer branch, is hidden
by them and is not weighed against them. -/
def reach (sites : List Site) (links : List Link) :
    Nat → List FeaturePath → List FeaturePath → List Bearer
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
def bearerOf (sites : List Site) (links : List Link) (path : FeaturePath) : Bearer :=
  match (reach sites links (links.length + 1) [path] []).eraseDups with
  | [] =>
    -- a feature of no part that nothing reaches keeps why it has no owner
    match sites.find? (·.path = path) with
    | some ⟨_, .unknown why, .stays, none⟩ => .unknown why
    | _ => .unknown .unpropagated
  | [b] => b
  | _ => .unknown .contradicted

/-- A formula of the model: its name, whether it is a sum of operands of an extensive kind,
and the paths of its operands. -/
structure Formula where
  /-- The name of the feature the formula gives a value to. -/
  name : FormulaName
  /-- Whether the formula is a sum whose operands are all of one extensive kind. -/
  sum : Summation
  /-- Its operands, as the model reaches them. -/
  operands : List FeaturePath
deriving DecidableEq, Repr, Inhabited

/-- **The verdict on a formula of a model**: each operand's bearer found by `bearerOf`, and
the operands adjudicated together. -/
def check (systems : List SystemDecl) (sites : List Site) (links : List Link) (f : Formula) : Verdict :=
  adjudicate systems f.sum (f.operands.map fun p => ⟨p, bearerOf sites links p⟩)

/-- The outcome, as a report names it: one of three words. -/
def Outcome.label : Outcome → String
  | .accepted => "accepted"
  | .rejected => "rejected"
  | .undecided => "cannot adjudicate"

/-- The ground of the verdict: the bearer or system that accepts, the operands that differ,
or what the model does not say. -/
def Verdict.ground : Verdict → String
  | .sameBearer b => s!"same bearer {b}"
  | .sameSystem s sort => s!"same system {s} (sort \"{sort.id}\")"
  | .aggregation => "aggregation of an extensive kind"
  | .different ops =>
    "different bearers: " ++ "; ".intercalate (ops.map fun o => s!"{o.path} is of {o.part}")
  | .cannotAdjudicate why => "; ".intercalate (why.map (·.describe))

/-- The verdict in one line, as a report prints it. -/
def Verdict.render (v : Verdict) : String := v.outcome.label ++ ": " ++ v.ground

/-! ## Laws -/

/-- The whole of a declared system is its `Composite`'s whole. -/
theorem SystemDecl.locate_whole (s : SystemDecl) : s.locate s.whole = some .whole := by
  simp [SystemDecl.locate]

/-- A listed part that is not the whole sits in the `Composite` as that part. -/
theorem SystemDecl.locate_part (s : SystemDecl) {b : PartName} (hb : b ∈ s.parts) (hw : b ≠ s.whole) :
    s.locate b = some (.part b) := by
  simp [SystemDecl.locate, hb, hw]

/-- A system holds exactly its whole and its listed parts: nothing reaches it by structure. -/
theorem SystemDecl.locate_isSome_iff (s : SystemDecl) (b : PartName) :
    (s.locate b).isSome = true ↔ b = s.whole ∨ b ∈ s.parts := by
  unfold SystemDecl.locate
  by_cases hw : b = s.whole
  · simp [hw]
  · by_cases hp : b ∈ s.parts <;> simp [hw, hp]

/-- **An extensive sum needs no system**: it is accepted over any operands. -/
theorem adjudicate_extensive (systems : List SystemDecl) (ops : List Operand) :
    adjudicate systems .ofExtensiveKind ops = .aggregation := rfl

/-- **Never silently accepted**: a formula with an operand whose bearer is unknown is not
accepted unless it is an extensive sum, whatever systems are declared. -/
theorem not_accepted_of_unknown (systems : List SystemDecl) (ops : List Operand)
    (h : unknowns ops ≠ []) : (adjudicate systems .other ops).outcome = .undecided := by
  unfold adjudicate
  cases hu : unknowns ops with
  | nil => exact absurd hu h
  | cons w ws => rfl

/-- The operands `borne` names are the operands it is given, in order. -/
theorem borne_paths : ∀ (ops : List Operand) (named : List Borne),
    borne ops = some named → named.map (·.path) = ops.map (·.path)
  | [], named, h => by cases h; rfl
  | o :: os, named, h => by
    unfold borne at h
    split at h
    · next n rest _ hr => cases h; simp [borne_paths os rest hr]
    · cases h

/-- A rejection names every operand of the formula, each with its bearer. -/
theorem different_names_operands (systems : List SystemDecl) (ops : List Operand)
    (named : List Borne) (h : adjudicate systems .other ops = .different named) :
    named.map (·.path) = ops.map (·.path) := by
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
          · next hb => cases h; exact borne_paths ops _ hb
          · cases h

/-- Without a declared system, two individuals are never accepted as one. -/
theorem two_individuals_different (a b : PartName) (pa pb : FeaturePath) (h : a ≠ b) :
    adjudicate [] .other [⟨pa, .individual a⟩, ⟨pb, .individual b⟩] = .different [⟨pa, a⟩, ⟨pb, b⟩] := by
  have hba : (b == a) = false := by simpa using fun e => h e.symm
  simp [adjudicate, unknowns, bearerParts, Bearer.part?, Bearer.individual?, borne, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop, hba]

/-- Nothing reaches from no feature. -/
theorem reach_nil (sites : List Site) (links : List Link) (fuel : Nat)
    (visited : List FeaturePath) : reach sites links fuel [] visited = [] := by
  cases fuel <;> simp [reach]

/-- **The nearest bearer hides a farther one**: a carrier one link from a settled feature has
that feature's bearer, whatever a longer branch would bring. -/
theorem bearerOf_nearest :
    bearerOf
      [⟨⟨"c"⟩, .usage ⟨"p"⟩, .crosses, none⟩, ⟨⟨"d"⟩, .usage ⟨"p"⟩, .crosses, none⟩,
       ⟨⟨"near"⟩, .individual ⟨"a"⟩, .stays, none⟩, ⟨⟨"far"⟩, .individual ⟨"b"⟩, .stays, none⟩]
      [⟨⟨"near"⟩, ⟨"c"⟩⟩, ⟨⟨"c"⟩, ⟨"d"⟩⟩, ⟨⟨"d"⟩, ⟨"far"⟩⟩] ⟨"c"⟩ = .individual ⟨"a"⟩ := by decide

/-- **The search reaches as far as the links go**: a bearer as many links away as the model
has links is found, the search's first step being the feature itself. -/
theorem bearerOf_farthest :
    bearerOf
      [⟨⟨"c"⟩, .usage ⟨"p"⟩, .crosses, none⟩, ⟨⟨"d"⟩, .usage ⟨"p"⟩, .crosses, none⟩,
       ⟨⟨"far"⟩, .individual ⟨"b"⟩, .stays, none⟩]
      [⟨⟨"c"⟩, ⟨"d"⟩⟩, ⟨⟨"d"⟩, ⟨"far"⟩⟩] ⟨"c"⟩ = .individual ⟨"b"⟩ := by decide

/-- **A cycle of links ends the search**: carriers linked in a ring, with no bearer among
them, have none, and the bearer one of them is linked to is still found. -/
theorem bearerOf_cycle :
    bearerOf
        [⟨⟨"c"⟩, .usage ⟨"p"⟩, .crosses, none⟩, ⟨⟨"d"⟩, .usage ⟨"p"⟩, .crosses, none⟩,
         ⟨⟨"e"⟩, .usage ⟨"p"⟩, .crosses, none⟩]
        [⟨⟨"c"⟩, ⟨"d"⟩⟩, ⟨⟨"d"⟩, ⟨"e"⟩⟩, ⟨⟨"e"⟩, ⟨"c"⟩⟩] ⟨"c"⟩
      = .unknown .unpropagated
    ∧ bearerOf
        [⟨⟨"c"⟩, .usage ⟨"p"⟩, .crosses, none⟩, ⟨⟨"d"⟩, .usage ⟨"p"⟩, .crosses, none⟩,
         ⟨⟨"e"⟩, .usage ⟨"p"⟩, .crosses, none⟩, ⟨⟨"far"⟩, .individual ⟨"b"⟩, .stays, none⟩]
        [⟨⟨"c"⟩, ⟨"d"⟩⟩, ⟨⟨"d"⟩, ⟨"e"⟩⟩, ⟨⟨"e"⟩, ⟨"c"⟩⟩, ⟨⟨"e"⟩, ⟨"far"⟩⟩] ⟨"c"⟩ = .individual ⟨"b"⟩ := by
  decide

/-- **A stated bearer wins**, whatever the feature's owner and whether or not it crosses. -/
theorem bearerOf_stated (sites : List Site) (links : List Link) (s : Site) (b : Bearer)
    (hs : sites.find? (·.path = s.path) = some s) (hb : s.stated = some b) :
    bearerOf sites links s.path = b := by
  simp [bearerOf, reach, reach_nil, hs, Site.settled, hb, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- **The default**: a feature of a part that does not cross an interface, with no stated
bearer, is its owner's. -/
theorem bearerOf_owned (sites : List Site) (links : List Link) (s : Site)
    (hs : sites.find? (·.path = s.path) = some s) (hb : s.stated = none) (hc : s.crossing = .stays)
    (ho : s.owner.part?.isSome) :
    bearerOf sites links s.path = s.owner := by
  have hset : s.settled = some s.owner := by
    unfold Site.settled
    rw [hb, hc]
    cases h : s.owner <;> simp_all [Bearer.part?]
  simp [bearerOf, reach, reach_nil, hs, hset, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- **A feature of no part takes the bearer a binding brings it**: it has no owner to be its
bearer, so the feature it is bound to supplies one. -/
theorem bearerOf_unowned_bound :
    bearerOf
      [⟨⟨"loose"⟩, .unknown .noPart, .stays, none⟩, ⟨⟨"d.gain"⟩, .individual ⟨"d"⟩, .stays, none⟩]
      [⟨⟨"loose"⟩, ⟨"d.gain"⟩⟩] ⟨"loose"⟩ = .individual ⟨"d"⟩ := by decide

/-- **A feature of no part that nothing reaches** keeps the reason it has no bearer. -/
theorem bearerOf_unowned_unlinked :
    bearerOf [⟨⟨"loose"⟩, .unknown .noPart, .stays, none⟩] [] ⟨"loose"⟩ = .unknown .noPart := by decide

/-- **A crossing feature is not its carrier's**: with no stated bearer and no link, it has
no bearer, whoever owns the port. -/
theorem bearerOf_crossing_unlinked (sites : List Site) (s : Site)
    (hs : sites.find? (·.path = s.path) = some s) (hb : s.stated = none) (hc : s.crossing = .crosses) :
    (bearerOf sites [] s.path).part? = none := by
  have hset : s.settled = none := by unfold Site.settled; rw [hb, hc]
  simp [bearerOf, reach, reach_nil, hs, hset, neighbors, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  split <;> rfl

/-- A report says "accepted" exactly when the verdict accepts. -/
theorem label_accepted (v : Verdict) : v.outcome.label = "accepted" ↔ v.outcome = .accepted := by
  cases v <;> simp [Verdict.outcome, Outcome.label]

/-- A report line begins with the outcome. -/
theorem render_eq (v : Verdict) : v.render = v.outcome.label ++ ": " ++ v.ground := rfl

end PropertyKindCalculus.SameSystem

end Interface
