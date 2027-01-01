module

public import Lean
public import Lean.Server.References
public import PropertyKindCalculus.ApiSurface
public import PropertyKindCalculus.ExtentRegistry
import all PropertyKindCalculus.Extent

/-!
# `unused-audit`: the declarations of this package that nothing reaches (`TOOLS.md` §7)

    lake exe unused-audit                      # the report: counts, then every finding by file
    lake exe unused-audit --gate               # exit 1 unless the findings are the committed baseline
    lake exe unused-audit --write-baseline     # rewrite the baseline from the current findings

A reachability audit over the built package, not a search of the sources. It imports every module
of the package in process and reads two graphs: the *kernel* graph (the constants a declaration's
type and value mention, instances and coercions included) and the *source* graph (the references
Lean's own `.ilean` index records, which also sees `#guard`, `#eval` and `example`). A declaration
is a **finding** when no root reaches it in either graph. The roots:

* every theorem (a stated law is a user) and every instance;
* every `#api_surface` entry (`PropertyKindCalculus/ApiSurface.lean`, the registry in `apiregistry/`);
* every item of the four categories (`categoryTypes`: kinds, attributes, substances, modes) and
  every declared `Provenance.Contract` (the subject of an audit command);
* every declaration of a consumer module (`examples/`, `tests/`, `HCP/`, `apps/`) and of a program
  (a module that declares `main`), every name a top-level command of any module mentions, and
  every name the blueprint (`blueprint/`, a package of its own) mentions;
* every elaborator, macro, parser and initializer (they are reached through syntax, not by name).

Only declarations written in a library module are reported: no constructor, projection, recursor or
compiler-generated auxiliary, and nothing from a dependency. `--gate` compares the findings with
`tools/unused-audit.baseline`, both ways: a new finding fails (state its law, or register it with a
reason), and so does a baseline line that is no longer a finding (delete the line).

`--gate` also reads the registry of extent pairings (`PropertyKindCalculus/ExtentRegistry.lean`),
because this is the program that imports the whole package with its proofs. It fails on a witness
`ExtentKind p e` whose seal was not applied by one of the three ways, and on a pairing registered in
a library module that the test pinning the full list does not import.
-/

public section

namespace Tools.UnusedAudit

open Lean

/-! ## The modules of the package -/

/-- What a source file is to the audit. -/
inductive Role where
  /-- A library module: its declarations are audited. -/
  | library
  /-- A consumer (examples, tests, lessons, applications): every declaration is a root. -/
  | consumer
  deriving DecidableEq, Repr

/-- Top-level directories whose modules use the libraries rather than extend them. -/
def consumerDirs : List String := ["examples", "tests", "HCP", "apps"]

/-- Top-level files that are the roots of consumer libraries. -/
def consumerFiles : List String := ["HCP.lean", "HCPWorksheets.lean"]

/-- Directories that hold no module of this package: build output, scripts run with `lean --run`. -/
def skippedDirs : List String := [".lake", ".git", ".github", "scripts"]

/-- The role of a file, from its path relative to the package root. -/
def roleOf (components : List String) : Role :=
  match components with
  | [file] => if consumerFiles.contains file then .consumer else .library
  | dir :: _ => if consumerDirs.contains dir then .consumer else .library
  | [] => .library

/-- A source file of the package and the module it builds. -/
structure SourceModule where
  name : Name
  path : System.FilePath
  role : Role

/-- The module names a file may have: under its top-level directory as source root, or the root. -/
def moduleCandidates (components : List String) : List Name :=
  let stem (file : String) : String := (file.dropEnd 5).toString
  let name (ps : List String) : Name :=
    (ps.dropLast.foldl (fun n p => Name.str n p) Name.anonymous).str (stem (ps.getLastD ""))
  (if components.length > 1 then [name components.tail] else []) ++ [name components]

/-- Every `.lean` file under `dir`, as path components relative to the package root. A directory
with a Lake configuration of its own is another package and is not entered. -/
partial def leanFiles (dir : System.FilePath) (rel : List String) : IO (Array (List String)) := do
  let mut out := #[]
  for entry in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    let here := rel ++ [entry.fileName]
    if ← entry.path.isDir then
      if rel.isEmpty && skippedDirs.contains entry.fileName then continue
      if (← (entry.path / "lakefile.lean").pathExists) || (← (entry.path / "lakefile.toml").pathExists) then
        continue
      out := out ++ (← leanFiles entry.path here)
    else if entry.fileName.endsWith ".lean" && here != ["lakefile.lean"] then
      out := out.push here
  return out

/-- The built modules of the package, and the source files that have no build output. -/
def sourceModules (root : System.FilePath) : IO (Array SourceModule × Array System.FilePath) := do
  let lib := root / ".lake" / "build" / "lib" / "lean"
  let mut mods := #[]
  let mut unbuilt := #[]
  for components in (← leanFiles root []) do
    let path : System.FilePath := "/".intercalate components
    let mut found := false
    for n in moduleCandidates components do
      if !found && (← (modToFilePath lib n "olean").pathExists) then
        mods := mods.push { name := n, path, role := roleOf components }
        found := true
    unless found do unbuilt := unbuilt.push path
  return (mods, unbuilt)

/-- Packages in this repository that use the libraries and build apart from them: every name
their reference indexes mention is a root. The gate needs them built. -/
def consumerPackages : List String := ["blueprint"]

/-- Every `.ilean` file under `dir` whose source file is still under `src`: a kept build directory
holds the index of a deleted module, and its references are no longer uses. -/
partial def ileanFiles (dir src : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for entry in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    if ← entry.path.isDir then out := out ++ (← ileanFiles entry.path (src / entry.fileName))
    else if entry.fileName.endsWith ".ilean" then
      if ← ((src / entry.fileName).withExtension "lean").pathExists then out := out.push entry.path
  return out

/-! ## Roots and findings -/

/-- Why a declaration is a root. The first class that applies is the one counted. -/
inductive RootClass where
  | registered | theorem | instance | categoryItem | contract | consumer | command | syntaxDriven
  deriving DecidableEq, Repr, Hashable

def RootClass.all : List RootClass :=
  [.registered, .theorem, .instance, .categoryItem, .contract, .consumer, .command, .syntaxDriven]

def RootClass.describe : RootClass → String
  | .registered => "registered with #api_surface"
  | .theorem => "theorems"
  | .instance => "instances"
  | .categoryItem => "items of the four categories"
  | .contract => "declared contracts (audit scopes and boundaries)"
  | .consumer => "declarations of, and names used by, consumer modules, programs and the blueprint"
  | .command => "named by a top-level command (#guard, #eval, example, …)"
  | .syntaxDriven => "elaborators, macros, parsers, initializers"

/-- The types whose inhabitants are items of the four categories, by last name component under
`PropertyKindCalculus`. The same list as `categoryTypes` of `tools/review/PkcReview/Fingerprint.lean`
(another Lake package, so it cannot be imported here). -/
def categoryTypes : List String :=
  ["SortOfSystem", "Sorted",
   "KindOfProperty", "DimensionedKind", "DedicatedKind", "LevelKind", "ProductKind", "QuotientKind",
   "ReciprocalKind", "PowerKind", "RealPowerKind", "TranscendentalKind", "ReferenceKind",
   "DifferenceKind", "OrderKind", "ExtentKind",
   "ExaminationPrinciple", "ExaminationMethod", "ExaminationProcedure",
   "System", "Object", "Component",
   "IndividualQuantity", "IndividualProperty", "Measurand"]

/-- A constant of this type is an item of one of the four categories. -/
def isCategoryItem (type : Expr) : Bool :=
  match type.getAppFn with
  | .const (.str ns last) _ => ns.getRoot == `PropertyKindCalculus && categoryTypes.contains last
  | _ => false

/-- A declared `Provenance.Contract`: the scope or boundary an audit command (`#kind_unkinded c`,
`#kind_boundary_audit c`, …) is run on. Those commands resolve `c` without recording a reference. -/
def isContract (type : Expr) : Bool :=
  type.getAppFn.constName? == some `PropertyKindCalculus.Provenance.Contract

/-- Types of declarations that syntax invokes: nothing names them, yet they run. -/
def syntaxDrivenTypes : List Name :=
  [``Lean.Elab.Command.CommandElab, ``Lean.Elab.Term.TermElab, ``Lean.Elab.Tactic.Tactic,
   ``Lean.Macro, ``Lean.ParserDescr, ``Lean.TrailingParserDescr, ``Lean.Parser.Parser,
   ``Lean.Parser.TrailingParser, ``Lean.PrettyPrinter.Unexpander,
   ``Lean.PrettyPrinter.Delaborator.Delab, ``Lean.Elab.Command.Linter, ``Lean.Elab.DerivingHandler]

/-- A declaration that syntax or start-up runs: an elaborator, a macro, a parser, an initializer. -/
def isSyntaxDriven (env : Environment) (n : Name) (info : ConstantInfo) : Bool :=
  (match info.type.getAppFn with
    | .const c _ => syntaxDrivenTypes.contains c
    | _ => false)
  || isIOUnitInitFn env n || isIOUnitBuiltinInitFn env n

/-- A declaration an author does not write: a constructor, a recursor, a projection, or a name the
elaborator or the compiler made up. -/
def isGenerated (env : Environment) (n : Name) (info : ConstantInfo) : Bool :=
  (privateToUserName n).isInternalDetail || n.hasMacroScopes || isAuxRecursor env n || isNoConfusion env n
  || env.isProjectionFn n
  || match info with
    | .ctorInfo _ | .recInfo _ | .quotInfo _ => true
    | _ => false

/-- What kind of declaration a finding is. -/
inductive FindingKind where
  | definition | type | axiom | opaque
  deriving DecidableEq, Repr

def FindingKind.describe : FindingKind → String
  | .definition => "def" | .type => "type" | .axiom => "axiom" | .opaque => "opaque"

/-- A declaration of a library module that no root reaches. -/
structure Finding where
  decl : Name
  kind : FindingKind
  path : System.FilePath
  /-- Line of the declaration in `path`, from 1. -/
  line : Nat

/-- The names that occur more than once, each listed once. `#api_surface` refuses a second entry
it can see; two registry modules that do not import each other are only seen together here. -/
def duplicatesOf (names : Array Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut dup : Std.HashSet Name := {}
  for n in names do
    if seen.contains n then dup := dup.insert n else seen := seen.insert n
  return dup.toArray.qsort (·.toString < ·.toString)

/-! ## The extent pairings -/

/-- The test that pins the full list of extent pairings. -/
def extentPairingList : Name := `PropertyKindCalculus.Tests.ExtentPairings

/-- The module that seals `ExtentKind`: the checked and the derived witness are proved there. -/
def extentModule : Name := `PropertyKindCalculus.Extent

/-- The module a constant was declared in. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)

/-- The constants that prove the seal: `extentSeal` itself, whose second component is a proof for
every pair, and every declaration of `extentModule` with the conclusion `ExtentKind.Authorized _ _`,
except the field of a witness that exists. -/
def extentGrants (env : Environment) (own : Std.HashMap Name ConstantInfo) : Array Name :=
  own.toArray.filterMap fun (n, info) =>
    let proves := n == ``PropertyKindCalculus.extentSeal
      || info.type.getForallBody.isAppOf ``PropertyKindCalculus.ExtentKind.Authorized
    if proves && moduleOf? env n == some extentModule
        && n != ``PropertyKindCalculus.ExtentKind.authorized then some n else none

/-- The declarations outside `extentModule` that prove the seal and are not registered pairings. -/
def extentBypasses (env : Environment) (own : Std.HashMap Name ConstantInfo) : Array Name :=
  let grants := extentGrants env own
  let registered := (PropertyKindCalculus.extentPairings env).map (·.decl)
  (own.toArray.filterMap fun (n, info) =>
    if moduleOf? env n != some extentModule && !registered.contains n
        && grants.any info.getUsedConstantsAsSet.contains then some n else none).qsort
    (·.toString < ·.toString)

/-- The modules `start` imports, itself included, among the modules of the environment. -/
def importClosure (env : Environment) (start : Name) : Std.HashSet Name := Id.run do
  let edges : Std.HashMap Name (Array Name) :=
    (env.header.moduleNames.zip env.header.moduleData).foldl (init := {}) fun t (m, d) =>
      t.insert m (d.imports.map (·.module))
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[start]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    stack := stack ++ edges.getD n #[]
  return seen

/-- The audit of one build. -/
structure Report where
  modules : Nat
  programs : Array Name
  unbuilt : Array System.FilePath
  /-- Consumer packages with no build output: their references are missing from the roots. -/
  unbuiltConsumers : Array String
  /-- Declarations written in library modules: what the audit could report. -/
  audited : Nat
  roots : List (RootClass × Nat)
  findings : Array Finding
  registered : Array PropertyKindCalculus.ApiSurfaceEntry
  /-- Registered declarations that another root reaches: the entry is no longer needed. -/
  redundant : Array Name
  /-- Declarations two registry modules register: one declaration has one entry and one reason. -/
  duplicates : Array Name
  /-- Declarations that prove the seal of `ExtentKind` outside the three ways. -/
  extentBypasses : Array Name
  /-- Extent pairings of library modules that `extentPairingList` does not import. -/
  unlistedPairings : Array PropertyKindCalculus.ExtentPairing

/-- The declarations `start` reaches along `edges`. -/
def reach (edges : Std.HashMap Name (Array Name)) (start : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    for m in edges.getD n #[] do
      unless seen.contains m do stack := stack.push m
  return seen

unsafe def auditUnsafe (root : System.FilePath) : IO Report := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- the modules of `root` are imported from `root`, whatever checkout launched the audit
  searchPathRef.modify ((root / ".lake" / "build" / "lib" / "lean") :: ·)
  let (mods, unbuilt0) ← sourceModules root
  let mut unbuilt := unbuilt0
  let lib := root / ".lake" / "build" / "lib" / "lean"
  -- the source graph: Lean's reference index of every module
  let mut ileans : Array (SourceModule × Lean.Server.Ilean) := #[]
  for m in mods do
    ileans := ileans.push (m, ← Lean.Server.Ilean.load (modToFilePath lib m.name "ilean"))
  -- a module that declares `main` is a program: two of them cannot be imported together
  let isProgram (i : Lean.Server.Ilean) : Bool := i.decls.contains "main"
  let programs := (ileans.filter (isProgram ·.2)).map (·.1.name)
  let imports := (ileans.filter (!isProgram ·.2)).map fun (m, _) => ({ module := m.name } : Import)
  let env ← importModules imports {} (trustLevel := 0) (loadExts := true)
  let roleOfModule : Std.HashMap Name Role := mods.foldl (fun t m => t.insert m.name m.role) {}
  -- the constants of the package, and the kernel graph among them
  let mut own : Std.HashMap Name ConstantInfo := {}
  let mut byText : Std.HashMap String Name := {}
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    if roleOfModule.contains env.header.moduleNames[idx.toNat]! then
      own := own.insert n info
      byText := byText.insert n.toString n
  let mut edges : Std.HashMap Name (Array Name) := {}
  for (n, info) in own do
    let mut out := (info.getUsedConstantsAsSet.toArray.filter own.contains)
    if let .inductInfo v := info then out := out ++ v.ctors.toArray
    edges := edges.insert n out
  -- the source graph, and the roots it gives
  let mut rootOf : Std.HashMap Name RootClass := {}
  let mut written : Std.HashMap Name (System.FilePath × Nat) := {}
  for (m, ilean) in ileans do
    let whole := m.role == .consumer || isProgram ilean
    let decls : Std.TreeMap String Lean.Lsp.DeclInfo := ilean.decls
    for (text, d) in decls.toList do
      if let some n := byText[text]? then written := written.insert n (m.path, d.rangeStartPosLine + 1)
    for (ident, info) in ilean.references do
      let .const _ text := ident | continue
      let some target := byText[text]? | continue
      for usage in info.usages do
        match usage.parentDecl?.bind (byText[·]?) with
        | some parent =>
          if whole then rootOf := rootOf.insertIfNew target .consumer
          else if parent != target then edges := edges.insert parent ((edges.getD parent #[]).push target)
        | none => rootOf := rootOf.insertIfNew target (if whole then .consumer else .command)
  -- the consumer packages: every name their reference indexes mention is a root
  let mut unbuiltConsumers := #[]
  for pkg in consumerPackages do
    let dir := root / pkg / ".lake" / "build" / "lib" / "lean"
    let files ← if ← dir.isDir then ileanFiles dir (root / pkg) else pure #[]
    if files.isEmpty then unbuiltConsumers := unbuiltConsumers.push pkg
    -- a consumer file with no index (a partial build) would drop the roots it gives
    for components in (← leanFiles (root / pkg) []) do
      let rel : System.FilePath := "/".intercalate components
      unless ← ((dir / rel).withExtension "ilean").pathExists do
        unbuilt := unbuilt.push ((pkg : System.FilePath) / rel)
    for file in files do
      for (ident, _) in (← Lean.Server.Ilean.load file).references do
        if let .const _ text := ident then
          if let some target := byText[text]? then rootOf := rootOf.insertIfNew target .consumer
  let registered := PropertyKindCalculus.apiSurfaceEntries env
  let moduleRole (n : Name) : Option Role :=
    (env.getModuleIdxFor? n).bind fun idx => roleOfModule[env.header.moduleNames[idx.toNat]!]?
  let mut others : Std.HashMap Name RootClass := rootOf
  for (n, info) in own do
    let cls : Option RootClass :=
      if info matches .thmInfo _ then some .theorem
      else if Meta.isInstanceCore env n then some .instance
      else if isCategoryItem info.type then some .categoryItem
      else if isContract info.type then some .contract
      else if moduleRole n == some .consumer then some .consumer
      else if isSyntaxDriven env n info then some .syntaxDriven
      else none
    if let some c := cls then others := others.insert n c
  let isRegistered (n : Name) : Bool := registered.any (·.decl == n)
  let reachedOthers := reach edges ((others.toArray.map (·.1)).filter (!isRegistered ·))
  let reached := reach edges (others.toArray.map (·.1) ++ registered.map (·.decl))
  let mut counts : Std.HashMap RootClass Nat := {}
  for e in registered do
    if own.contains e.decl then counts := counts.insert .registered (counts.getD .registered 0 + 1)
  for (n, c) in others do
    unless isRegistered n do counts := counts.insert c (counts.getD c 0 + 1)
  let mut findings : Array Finding := #[]
  let mut audited := 0
  for (n, info) in own do
    if moduleRole n != some .library || isGenerated env n info then continue
    let some (path, line) := written[n]? | continue
    audited := audited + 1
    if reached.contains n then continue
    let kind : FindingKind := match info with
      | .inductInfo _ => .type
      | .axiomInfo _ => .axiom
      | .opaqueInfo _ => .opaque
      | _ => .definition
    findings := findings.push { decl := n, kind, path, line }
  let before (a b : Finding) : Bool :=
    a.path.toString < b.path.toString || (a.path == b.path && (a.line < b.line ||
      (a.line == b.line && a.decl.toString < b.decl.toString)))
  let listed := importClosure env extentPairingList
  let unlistedPairings := (PropertyKindCalculus.extentPairings env).filter fun e =>
    roleOfModule[e.module]? == some .library && !listed.contains e.module
  return {
    extentBypasses := extentBypasses env own, unlistedPairings
    modules := imports.size, programs, unbuilt, unbuiltConsumers, audited
    roots := RootClass.all.map fun c => (c, counts.getD c 0)
    findings := findings.qsort before
    registered
    redundant := (registered.map (·.decl)).filter reachedOthers.contains
    duplicates := duplicatesOf (registered.map (·.decl)) }

/-- The audit of the package built under `root`. -/
@[implemented_by auditUnsafe] opaque audit (root : System.FilePath) : IO Report

/-! ## The baseline and the gate -/

/-- The committed baseline: one declaration name per line; `#` starts a comment. -/
def baselinePath : System.FilePath := "tools/unused-audit.baseline"

def baselineHeader : String :=
  "# Findings of `lake exe unused-audit` that predate the gate (TOOLS.md §7).\n\
   # One declaration per line. Lines leave this file; none is added by hand:\n\
   # a new finding gets its law (a theorem that uses it) or an `#api_surface` entry with a reason.\n"

/-- The declaration names a baseline text lists. -/
def parseBaseline (text : String) : List String :=
  (text.splitOn "\n").map (·.trimAscii.toString) |>.filter fun l => !l.isEmpty && !l.startsWith "#"

/-- What the gate compares: the findings no baseline line covers, and the lines no finding needs. -/
structure Drift where
  added : List String
  stale : List String
  deriving DecidableEq, Repr

/-- The drift of `findings` against `baseline`. -/
def drift (findings baseline : List String) : Drift :=
  { added := findings.filter (!baseline.contains ·), stale := baseline.filter (!findings.contains ·) }

/-- The lines of `baseline` that `base`, the baseline of the target branch, does not have: a
change may shorten the baseline, never extend it. -/
def grown (baseline base : List String) : List String := baseline.filter (!base.contains ·)

/-- No growth exactly when every line of the baseline was already in the target branch's. -/
theorem grown_nil_iff (baseline base : List String) :
    grown baseline base = [] ↔ ∀ b ∈ baseline, b ∈ base := by
  simp [grown, List.filter_eq_nil_iff]

/-- The gate's verdict: nothing added, nothing stale. -/
def Drift.clean (d : Drift) : Bool := d.added.isEmpty && d.stale.isEmpty

/-- The exit code's theorem: the gate passes exactly when the findings and the baseline list the
same declarations. -/
theorem drift_clean_iff (findings baseline : List String) :
    (drift findings baseline).clean = true ↔
      (∀ f ∈ findings, f ∈ baseline) ∧ (∀ b ∈ baseline, b ∈ findings) := by
  simp [Drift.clean, drift, List.filter_eq_nil_iff]

/-! ## The command line -/

def version : String := "unused-audit 1"

def usage : String := "\n".intercalate [
  "usage: unused-audit [-r|--root DIR] [-g|--gate] [-w|--write-baseline] [-b|--base-baseline FILE] [-q|--quiet]",
  "  (no option)            report: counts, then every finding as path:line: kind name",
  "  -g, --gate             exit 1 unless the findings are exactly tools/unused-audit.baseline,",
  "                         or a source file of the package has no build output",
  "  -w, --write-baseline   rewrite tools/unused-audit.baseline from the current findings",
  "  -q, --quiet            counts only",
  "  -r, --root DIR         the package root (default: the current directory)",
  "  -b, --base-baseline FILE  the baseline of the target branch; --gate exits 1 if the committed",
  "                         baseline has a line it lacks, and --write-baseline writes no such line",
  "  -h, --help             this text",
  "  -V, --version          the tool's version",
  "Run it after the build (`bash scripts/build-all-libs-examples.sh`): it reads the build output."]

structure Options where
  root : System.FilePath := "."
  gate : Bool := false
  write : Bool := false
  quiet : Bool := false
  /-- The baseline of the branch a change is proposed to: the gate refuses a line it lacks. -/
  base : Option System.FilePath := none

/-- The options of a command line, or the argument that is not one. -/
def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "-g" :: r, o | "--gate" :: r, o => parseArgs r { o with gate := true }
  | "-w" :: r, o | "--write-baseline" :: r, o => parseArgs r { o with write := true }
  | "-q" :: r, o | "--quiet" :: r, o => parseArgs r { o with quiet := true }
  | "-r" :: d :: r, o | "--root" :: d :: r, o => parseArgs r { o with root := d }
  | "-b" :: p :: r, o | "--base-baseline" :: p :: r, o => parseArgs r { o with base := some p }
  | a :: _, _ => .error a

def main (args : List String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then IO.println usage; return 0
  if args.contains "-V" || args.contains "--version" then IO.println version; return 0
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error a => IO.eprintln s!"unused-audit: unknown argument '{a}'\n{usage}"; return 2
  let start ← IO.monoMsNow
  let r ← audit o.root
  let ms := (← IO.monoMsNow) - start
  IO.println s!"unused-audit: {r.modules} modules imported, {r.programs.size} programs read from \
    their reference index, {r.audited} declarations written in library modules ({ms} ms)"
  IO.println "roots:"
  for (c, n) in r.roots do IO.println s!"  {n}\t{c.describe}"
  unless r.redundant.isEmpty do
    IO.println s!"registered declarations another root now reaches ({r.redundant.size}); \
      the #api_surface entry can go:"
    for n in r.redundant do IO.println s!"  {n}"
  unless r.unbuilt.isEmpty do
    IO.println s!"source files with no build output ({r.unbuilt.size}), not audited:"
    for p in r.unbuilt do IO.println s!"  {p}"
  for pkg in r.unbuiltConsumers do
    IO.println s!"consumer package '{pkg}' has no build output: what it uses is not counted as a root"
  IO.println s!"findings: {r.findings.size} declarations no root reaches"
  unless o.quiet do
    for f in r.findings do IO.println s!"{f.path}:{f.line}: {f.kind.describe} {f.decl}"
  let names := r.findings.toList.map (·.decl.toString)
  let file := o.root / baselinePath
  unless r.duplicates.isEmpty do
    for n in r.duplicates do
      IO.eprintln s!"unused-audit: '{n}' has more than one #api_surface entry: keep one, with one reason."
    return 1
  if (o.write || o.gate) && !(r.unbuilt.isEmpty && r.unbuiltConsumers.isEmpty) then
    IO.eprintln "unused-audit: incomplete build: build every target and the blueprint first \
      (scripts/build-all-libs-examples.sh, then `lake build` in blueprint/)"
    return 1
  if o.write then
    let sorted := names.mergeSort (· ≤ ·)
    -- writing is held to the same rule as the gate: no line the target branch's baseline lacks
    if let some p := o.base then
      let g := grown sorted (parseBaseline (← IO.FS.readFile p))
      unless g.isEmpty do
        for n in g do
          IO.eprintln s!"unused-audit: '{n}' is not in the target branch's baseline: not written. \
            State its law or register it with `#api_surface`; see AGENTS.md."
        return 1
    IO.FS.writeFile file (baselineHeader ++ "\n".intercalate sorted ++ (if sorted.isEmpty then "" else "\n"))
    IO.println s!"wrote {file}: {sorted.length} lines"
    return 0
  if o.gate then
    for n in r.extentBypasses do
      IO.eprintln s!"unused-audit: '{n}' proves an extent pairing that is not registered: state it \
        with `extent_pairing`, which requires the source."
    for e in r.unlistedPairings do
      IO.eprintln s!"unused-audit: the extent pairing '{e.decl}' ({e.module}) is not in the list \
        {extentPairingList} pins: import its module there."
    let baseline := parseBaseline (← IO.FS.readFile file)
    let d := drift names baseline
    let g ← match o.base with
      | some p => pure (grown baseline (parseBaseline (← IO.FS.readFile p)))
      | none => pure []
    for n in g do
      IO.eprintln s!"unused-audit: '{n}' was added to {baselinePath}: the baseline only shrinks. \
        State its law or register it with `#api_surface`; see AGENTS.md."
    for n in d.added do
      IO.eprintln s!"unused-audit: new finding '{n}': nothing reaches it. State its law (a theorem \
        that uses it), or register it in apiregistry/ with `#api_surface {n} \"reason\"`; see AGENTS.md."
    for n in d.stale do
      IO.eprintln s!"unused-audit: '{n}' is in {baselinePath} but is no longer a finding: delete the line."
    return if d.clean && g.isEmpty && r.extentBypasses.isEmpty && r.unlistedPairings.isEmpty then 0 else 1
  return 0

end Tools.UnusedAudit

end
