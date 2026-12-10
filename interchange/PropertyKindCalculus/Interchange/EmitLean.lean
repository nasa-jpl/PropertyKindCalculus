/-
# `EmitLean` — print a `PkcModel` as a Lean module the kernel re-checks

The last step of the SysML → Lean half. A model read from the DSL becomes an ordinary Lean
module of the calculus: `ExaminationPrinciple` and `KindOfProperty` definitions, one `Edge`
inductive for the declared specializations, `KindMul`/`KindDiv` instances for the table edges
and `ProductKind`/`QuotientKind` theorems for the authored ones (each discharged by the
calculus's smart constructors, so the ratio-scale gate is *checked*, not copied), the
boundaries as `Provenance.Contract String String` values with their relations and
requirements, and the tapes as `Paradigm.TapeGraph` values with their ordering decided.

What the SysML author asserted beyond this — a `@Checked` citation — is not restated as a
theorem: a citation names a declaration the importer verifies exists; the generated module
records it in a comment beside the element. The module is what `lake build` then accepts or
refuses, which is how a SysML model receives the calculus's verdicts.
-/

module

public import PropertyKindCalculus.Interchange.Model
public import PropertyKindCalculus.Interchange.Bearers

@[expose] public section Blanket

namespace PropertyKindCalculus.Interchange.EmitLean

open PropertyKindCalculus.Interchange

/-- A Lean identifier for an element name: letters, digits and `_` kept, everything else
replaced by `_`; a leading digit prefixed. Any name of the model is written by its text. -/
def ident {α : Type} [ToString α] (a : α) : String :=
  let s := toString a
  let core := s.map fun c => if c.isAlphanum || c == '_' then c else '_'
  let core := if core.isEmpty then "_" else core
  if core.front.isDigit then "_" ++ core else core

/-- A Lean string literal, of the text of any name or wording of the model. -/
def str {α : Type} [ToString α] (a : α) : String :=
  let s := toString a
  "\"" ++ (s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n" else acc.push c) "") ++ "\""

def optStr {α : Type} [ToString α] : Option α → String
  | some s => s!"some {str s}"
  | none => "none"

def strList {α : Type} [ToString α] (ss : List α) : String := "[" ++ String.intercalate ", " (ss.map str) ++ "]"

def nameList (ss : List DeclName) : String := "[" ++ String.intercalate ", " (ss.map ("`" ++ ·.name)) ++ "]"

/-- A `Lean.Name` literal, `.anonymous` for none. -/
def nameLit {α : Type} [ToString α] : Option α → String
  | some a => let s := toString a; if s.isEmpty then ".anonymous" else "`" ++ s
  | none => ".anonymous"

def natList (ns : List Nat) : String := "[" ++ String.intercalate ", " (ns.map toString) ++ "]"

def scaleCtor : Scale → String
  | .nominal => ".nominal" | .ordinal => ".ordinal" | .interval => ".interval" | .ratio => ".ratio"

def dirCtor : PortDir → String
  | .input => ".input" | .config => ".config" | .param => ".param" | .output => ".output"
  | .conditional => ".conditional"

def roleCtor : BoundaryRole → String
  | .model => ".model" | .specification => ".specification"

def relationCtor : RelationKind → String
  | .inverts => ".inverts" | .refines => ".refines" | .equals => ".equals" | .boundedBy => ".boundedBy"

def transferCtor (l : License) : String :=
  match l.transfer with
  | .exact => ".exact `" ++ l.witness.name | .nonneg => ".nonneg `" ++ l.witness.name
  | .restated => ".restated `" ++ l.witness.name

def requirementCtor : RequirementKind → String
  | .provable => ".provable" | .empirical => ".empirical"

def scopeCtor : ReqScope → String
  | .all => ".all" | .sort s => ".sort " ++ nameLit (some s)
  | .objects os => ".objects " ++ nameList os | .decided d => ".decided " ++ nameLit (some d)

/-- Text destined for a comment: one line, with neither a comment terminator nor a nested
comment opener in it — a model is input, not code, and must not be able to end its comment
and start a command. -/
def commentText {α : Type} [ToString α] (a : α) : String :=
  let s := toString a
  ((s.map fun c => if c == '\n' || c == '\r' then ' ' else c).replace "-/" "- /").replace "/-" "/ -"

def citationComment (source : Option DeclName) (checked : List Checked) : List String :=
  (source.map fun s => s!"-- source: {commentText s}").toList
    ++ checked.map fun c =>
      s!"-- checked: {commentText c.decl}" ++ (c.statement.map (s!" — {commentText ·}")).getD ""

/-- The module's principle definitions. -/
def principles (m : PkcModel) : List String :=
  m.principles.flatMap fun p =>
    citationComment p.source [] ++
    [s!"def {ident p.name} : ExaminationPrinciple := \{ id := {str p.id} }", ""]

/-- The module's kind definitions — `KindOfProperty` values; the dimension vector and the
catalogue locators ride along as documentation, the dimension layer being PhysLib-backed. -/
def kinds (m : PkcModel) : List String :=
  m.kinds.flatMap fun k =>
    let principleId := k.principle.bind fun pn => (m.principles.find? (·.name == pn)).map (·.id)
    let doc := [k.standardRef.map (s!"standard: {·}"), k.catalogueItem.map (s!"item: {·}"),
                k.symbol.map (s!"symbol: {·}"), k.coherentUnit.map (s!"coherent unit: {·}"),
                if k.dimension.isEmpty then none else
                  some ("dimension: " ++ String.intercalate " · " (k.dimension.map fun d =>
                    s!"{d.base}^{if d.den == 1 then toString d.num else s!"({d.num}/{d.den})"}"))].filterMap id
    citationComment k.source k.checked ++
    (if doc.isEmpty then [] else [s!"/-- {commentText (String.intercalate "; " doc)} -/"]) ++
    [s!"def {ident k.name} : KindOfProperty :=",
     s!"  \{ id := {str k.id}, scale := {scaleCtor k.scale}, examPrinciple := {optStr principleId} }", ""]

/-- The specialization relation, one constructor per declared edge. -/
def specialization (m : PkcModel) : List String :=
  let ctors := m.kinds.flatMap fun k => k.specializes.map fun g =>
    s!"  | {ident k.name}_{ident g} : Edge {ident k.name} {ident g}"
  if ctors.isEmpty then [] else
  ["/-- The declared specializations: `Specializes Edge` is their transitive closure. -/",
   "inductive Edge : KindOfProperty → KindOfProperty → Prop"] ++ ctors ++ [""]

/-- The kind algebra: table edges as instances, authored product/quotient laws as theorems,
both built by the smart constructors whose ratio-scale gates `rfl` decides. Other families
are recorded for the reader — their laws need the witness the citation names. -/
def algebra (m : PkcModel) : List String :=
  m.edges.flatMap fun e =>
    let ks := e.operands ++ e.result.toList |>.map ident
    let args := String.intercalate " " ks
    citationComment e.source e.checked ++
    (match e.kind, e.form, ks.length with
    | .product, .table, 3 => [s!"instance : KindMul {args} := ⟨ProductKind.ofRatio {args}⟩"]
    | .quotient, .table, 3 => [s!"instance : KindDiv {args} := ⟨QuotientKind.ofRatio {args}⟩"]
    | .product, .witness, 3 => [s!"theorem {ident e.name} : ProductKind {args} := ProductKind.ofRatio {args}"]
    | .quotient, .witness, 3 => [s!"theorem {ident e.name} : QuotientKind {args} := QuotientKind.ofRatio {args}"]
    | k, _, _ => [commentText s!"-- {repr k} edge {e.name}: {args} (witness required; not generated)"]) ++ [""]

def dedicated (m : PkcModel) : List String :=
  m.dedicated.flatMap fun d =>
    citationComment d.source [] ++
    [s!"def {ident d.name} : DedicatedKind :=",
     s!"  \{ sort := \{ id := {str d.sort.id} }, component := \{ id := {str d.component.id} }, kind := {ident d.kind} }", ""]

def units (m : PkcModel) : List String :=
  m.units.flatMap fun u =>
    citationComment u.source [] ++
    [s!"def {ident u.name} : MetrologicalUnit := \{ kind := {ident u.kind}, symbol := {str u.symbol} }", ""]

def tierCtor (i : Intro) : String :=
  match i.tier with
  | .derived => ".derived" | .gated => ".gated"
  | .attested => s!".attested {str ((i.reason.map (·.text)).getD "")}"

def aggregationCtor (a : Aggregation) : String :=
  let w := nameLit a.witness
  match a.cls with
  | .extensive => ".extensive" | .intensive => ".intensive" | .wholeProper => ".wholeProper"
  | .quasiExtensive => s!"(.quasiExtensive {w})" | .conditionallyExtensive => s!"(.conditionallyExtensive {w})"
  | .countKeyed => s!"(.countKeyed {w})" | .extensiveAbout => s!"(.extensiveAbout {w})"
  | .interfaceLicensed => s!"(.interfaceLicensed {w})"

def familyCtor (o : Occurrence) : String :=
  match o.family with
  | .product => ".product" | .quotient => ".quotient" | .reciprocal => ".reciprocal"
  | .transcendental => ".transcendental" | .reference => ".reference" | .additive => ".additive"
  | .tableMul => ".tableMul" | .tableDiv => ".tableDiv" | .copy => ".copy"
  | .realPower => ".realPower"
  | .power => s!"(.power (({o.powerNum.getD 1} : Rat) / {o.powerDen.getD 1}))"
  | .step => s!"(.step {nameLit o.member} {match o.inst with | some i => s!"(some {i})" | none => "none"} {o.arity.getD 0})"
  | .select => s!"(.select {o.arity.getD 0})"

/-- The boundaries, over `String` nodes and kind names — the declared signature as data —
each with the provenance hypergraph the model states for it and the two verdicts the
calculus gives such a pair: the graph holds together (`wellFormed`) and it is the graph
of that boundary (`agrees`), both decided by the kernel. -/
def modules (m : PkcModel) : List String :=
  m.modules.flatMap fun b =>
    let ports := b.ports.map fun p => s!"⟨{str p.node.name}, {str p.kind.name}, {dirCtor p.dir}⟩"
    let intros := b.intros.map fun i => s!"⟨{str i.node}, {str i.kind}, {tierCtor i}⟩"
    let occs := b.occurrences.map fun o =>
      s!"\{ family := {familyCtor o}, operands := [{String.intercalate ", " (o.operands.map fun x => s!"({str x.node}, {str x.kind})")}], " ++
      s!"result := {str o.result}, resultKind := {str o.resultKind}, site := {str o.site}, op := {nameLit o.op} }"
    let name := ident b.name
    citationComment b.source b.checked ++
    [s!"def {name} : Provenance.Contract String String where",
     s!"  name := {str b.title}",
     s!"  members := {nameList b.members}",
     s!"  ports := [{String.intercalate ", " ports}]",
     s!"  exits := {strList b.exits}",
     s!"  deciders := [{String.intercalate ", " (b.deciders.map fun d => s!"({str d.node}, " ++ "`" ++ d.decider.name ++ ")")}]",
     s!"  aggregations := [{String.intercalate ", " (b.aggregations.map fun a => s!"({str a.node}, {aggregationCtor a})")}]",
     s!"  suppliers := [{String.intercalate ", " (b.suppliers.map fun d => s!"({str d.node}, " ++ "`" ++ d.supplier.name ++ ")")}]",
     s!"  role := {roleCtor b.role}", ""] ++
    (match b.hypergraph with
     | .unstated =>
      [s!"-- `{name}` states no hypergraph (`hypergraph = false`): a contract only, no wiring verdict.", ""]
     | .stated =>
      [s!"/-- The provenance hypergraph the model states for `{name}`. -/",
       s!"def {name}_graph : Provenance String String where",
       s!"  ports := [{String.intercalate ", " ports}]",
       s!"  intros := [{String.intercalate ", " intros}]",
       s!"  occurrences := [{String.intercalate ",\n    " occs}]",
       s!"  exits := {strList b.exits}", "",
       s!"example : ({name}_graph).wellFormed = true := by decide",
       s!"example : ({name}).agrees {name}_graph = true := by decide", ""])

def relations (m : PkcModel) : List String :=
  m.relations.flatMap fun r =>
    citationComment r.source [] ++
    [s!"def {ident r.name} : Provenance.Relation where",
     s!"  left := {nameLit (some r.left)}", s!"  right := {nameLit (some r.right)}", s!"  kind := {relationCtor r.kind}",
     s!"  witness := {nameLit (some r.witness)}", s!"  claim := {str ((r.claim.map (·.text)).getD "")}",
     s!"  tolerance := {nameLit r.tolerance}", s!"  hypotheses := {nameList r.hypotheses}",
     s!"  licenses := [{String.intercalate ", " (r.licenses.map fun l => s!"⟨{str l.rung}, {transferCtor l}⟩")}]",
     s!"  wellPosed := {nameLit r.wellPosed}", s!"  domain := {nameLit r.domain}",
     s!"  ambiguity := {nameLit r.ambiguity}", ""]

def requirements (m : PkcModel) : List String :=
  m.requirements.flatMap fun r =>
    citationComment r.source [] ++
    (r.port.map fun p => s!"-- port: {commentText p} (a rendered NodeId; not rebuilt)").toList ++
    [s!"def {ident r.name} : Provenance.Requirement where",
     s!"  name := {str r.title}", s!"  statement := {str r.statement}",
     s!"  kind := {requirementCtor r.kind}", s!"  governs := {nameLit (some r.governs)}",
     s!"  scope := {scopeCtor r.scope}",
     s!"  witness := {nameLit r.witness}", s!"  spotChecks := {nameList r.spotChecks}",
     s!"  absent := {nameLit r.absent}", s!"  referents := {nameList r.referents}", ""]

/-- The tapes, each with its build-order invariant decided by the kernel. -/
def tapes (m : PkcModel) : List String :=
  m.tapes.flatMap fun t =>
    let vs := t.vertices.map fun v => s!"⟨{optStr v.name}, {natList v.parents}⟩"
    citationComment t.source t.checked ++
    [s!"def {ident t.name} : Paradigm.TapeGraph := \{ vertices := [{String.intercalate ", " vs}] }",
     s!"example : ({ident t.name}).ordered = true := by decide", ""]

def tapeMatches (m : PkcModel) : List String :=
  m.tapeMatches.flatMap fun x =>
    citationComment x.source x.checked ++
    ["/-- " ++ commentText (s!"match {x.name}: module `{x.moduleName}` realized on tape `{x.tape}`" ++
       (x.carrier.map fun c => s!" at rung {c.rung}" ++ (c.platform.map (s!" on {·}")).getD "").getD "") ++ " -/",
     s!"def {ident x.name} : Paradigm.Match String :=",
     s!"  \{ components := [{String.intercalate ", " (x.components.map fun c => s!"({str c.node}, {natList c.vertices})")}],",
     s!"    realized := [{String.intercalate ", " (x.realized.map fun r => s!"⟨{r.occ}, {natList r.interior}⟩")}] }",
     (match m.modules.find? (·.name == x.moduleName) with
      | some b => match b.hypergraph with
          | .unstated => s!"-- `{ident x.moduleName}` states no hypergraph: no acceptance verdict for this match."
          | .stated => s!"example : ({ident x.name}).accepts {ident x.moduleName}_graph {ident x.tape} = true := by decide"
      | none => s!"-- module `{ident x.moduleName}` is not in this model: no acceptance verdict for this match."), ""]

def partCtor (n : SameSystem.PartName) : String := s!"⟨{str n.name}⟩"

def pathCtor (p : SameSystem.FeaturePath) : String := s!"⟨{str p.path}⟩"

def ctorList (xs : List String) : String := "[" ++ String.intercalate ", " xs ++ "]"

def noBearerCtor : SameSystem.NoBearer → String
  | .noPart => ".noPart"
  | .unpropagated => ".unpropagated"
  | .contradicted => ".contradicted"
  | .statedOf bs => s!".statedOf {ctorList (bs.map partCtor)}"

def bearerCtor : SameSystem.Bearer → String
  | .individual n => s!".individual {partCtor n}"
  | .usage n => s!".usage {partCtor n}"
  | .unknown w => s!".unknown ({noBearerCtor w})"

def crossingCtor : SameSystem.Crossing → String
  | .stays => ".stays"
  | .crosses => ".crosses"

def summationCtor : SameSystem.Summation → String
  | .ofExtensiveKind => ".ofExtensiveKind"
  | .other => ".other"

def gapCtor : SameSystem.Gap → String
  | .noBearer p w => s!".noBearer {pathCtor p} ({noBearerCtor w})"
  | .notIndividual n => s!".notIndividual {partCtor n}"
  | .noOperand => ".noOperand"

def verdictCtor : SameSystem.Verdict → String
  | .sameBearer b => s!".sameBearer {partCtor b}"
  | .sameSystem s sort => s!".sameSystem ⟨{str s.name}⟩ ⟨{str sort.id}⟩"
  | .aggregation => ".aggregation"
  | .different ops => s!".different {ctorList (ops.map fun o => s!"⟨{pathCtor o.path}, {partCtor o.part}⟩")}"
  | .cannotAdjudicate why => s!".cannotAdjudicate {ctorList (why.map gapCtor)}"

/-- The bearer layer: the declared systems, the features with their owners and stated
bearers, the links, and for each formula the same-system verdict as a theorem — the kernel
recomputes `SameSystem.check` and refuses the module if the verdict written is not the one
the rule gives. A rejection and a "cannot adjudicate" are theorems too: the module records
them, and `Bearers.report` is how they are reported. Nothing is written for a model with no
formula. -/
def bearers (m : PkcModel) : List String :=
  if m.formulas.isEmpty then [] else
  let systems := (Bearers.systems m).map fun s =>
    s!"⟨⟨{str s.name.name}⟩, ⟨{str s.sort.id}⟩, {partCtor s.whole}, {ctorList (s.parts.map partCtor)}⟩"
  let sites := (Bearers.sites m).map fun s =>
    s!"⟨{pathCtor s.path}, {bearerCtor s.owner}, {crossingCtor s.crossing}, " ++
      (match s.stated with | some b => s!"some ({bearerCtor b})" | none => "none") ++ "⟩"
  let links := (Bearers.links m).map fun l => s!"⟨{pathCtor l.source}, {pathCtor l.target}⟩"
  ["/-! ## Bearers: whose quantity each operand is, and the same-system verdict on each formula -/", "",
   "/-- The systems the model declares: a whole and its listed parts under a sort. -/",
   s!"def bearerSystems : List SameSystem.SystemDecl := [{String.intercalate ",\n  " systems}]", "",
   "/-- The features the formulas and links reach: path, owner, crossing, stated bearer. -/",
   s!"def bearerSites : List SameSystem.Site := [{String.intercalate ",\n  " sites}]", "",
   "/-- The features a flow, a binding or a connection relates: source, target. -/",
   s!"def bearerLinks : List SameSystem.Link := {ctorList links}", ""] ++
  (Bearers.report m).flatMap fun a =>
    let g := Bearers.formula m a.formula
    ["/-- " ++ commentText a.render ++ " -/",
     s!"theorem {ident g.name.name}_bearers :",
     s!"    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨{str g.name.name}⟩, {summationCtor g.sum}, {ctorList (g.operands.map pathCtor)}⟩",
     s!"      = {verdictCtor a.verdict} := by decide", ""]

/-- The whole module. `moduleName` is the Lean module the text is written as. -/
def emit (m : PkcModel) (moduleName : String := s!"Generated.{ident m.packageName}") : String :=
  let header := [
    "module",
    "",
    "public import PropertyKindCalculus",
    "public import PropertyKindCalculus.Paradigm.TapeGraph",
    "",
    s!"/-! # `{moduleName}` — generated from the SysML v2 PKC model `{m.packageName}`",
    "",
    "Written by `PropertyKindCalculus.Interchange.EmitLean`; the kernel's acceptance of this module is",
    "the calculus's verdict on the model. Do not edit — re-import the model instead. -/",
    "",
    "@[expose] public section Blanket",
    "",
    s!"namespace {ident m.packageName}",
    "",
    "open PropertyKindCalculus",
    ""]
  let body := principles m ++ kinds m ++ specialization m ++ algebra m ++ dedicated m ++ units m
    ++ modules m ++ relations m ++ requirements m ++ tapes m ++ tapeMatches m ++ bearers m
  let footer := [s!"end {ident m.packageName}", "", "end Blanket", ""]
  String.intercalate "\n" (header ++ body ++ footer)

end PropertyKindCalculus.Interchange.EmitLean

end Blanket
