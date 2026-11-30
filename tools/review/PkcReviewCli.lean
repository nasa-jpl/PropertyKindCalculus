module

public import PkcReview.Fingerprint
public import Prov

/-!
# `pkc-review` — fingerprints, status and records for the review ledgers (`reviews/README.md`)

* `pkc-review fingerprint` prints the artifact IRI, method and fingerprint of files or declarations:
  the `-a`, `-m` and `-f` of `prov-review status`.
* `pkc-review status` reads every ledger under `reviews/` and reports where each module stands, and
  with `--items` each item of the four categories, by `Prov.Review.statusIn`.
* `pkc-review record` appends one review of one artifact to its module's ledger, for the reviewer
  to commit signed.
* `pkc-review self-test` checks the SHA-256 against the FIPS 180-4 vectors.
-/

public section

namespace PkcReview
open Prov.DM Prov.Review

def version : String := "1"

def usage : String := "usage: pkc-review fingerprint (-M|--modules | -m|--module PATH | -I|--items | -d|--declaration NAME)
       pkc-review status [-I|--items] [-l|--list]
       pkc-review record (-m|--module PATH | -d|--declaration NAME) -w|--reviewer IRI
                         -v|--verdict accepted|accepted-with-changes|rejected -n|--rationale TEXT
                         [-c|--commit REV] [-s|--started TIME] [-e|--ended TIME]
       pkc-review self-test
       pkc-review -h|--help
       pkc-review -V|--version

options of every command:
  -r, --root DIR   the repository root (default: the current directory)

fingerprint prints one line per artifact, tab-separated: category, declaration, path, artifact
IRI, fingerprint method IRI, fingerprint. status prints a Markdown report, or with --list the same
lines with the status first. --items and --declaration read the build of the root package: run
them through scripts/review.sh. record writes the ledger of the artifact's file; REV (default
HEAD) is the commit the artifact was read at, and the file must be as it is at that commit. TIME
is an xsd:dateTime (default: now, UTC).

exit status: 0 done; 1 refused, the self-test failed, or a file is not built; 64 bad command line."

/-! ## Status -/

/-- Where an artifact stands: its own status, or accepted with the file it is in. -/
inductive Standing where
  | own (s : Status)
  | throughModule (withChanges : Bool)
deriving DecidableEq, Inhabited

/-- The columns of the report, in order. -/
def standings : List (String × (Standing → Bool)) := [
  ("accepted", (· == .own (.reviewed .accepted))),
  ("accepted with changes", (· == .own (.reviewed .acceptedWithChanges))),
  ("rejected", (· == .own (.reviewed .rejected))),
  ("through its module", (· == .throughModule false)),
  ("through its module, with changes", (· == .throughModule true)),
  ("changed since review", (· == .own .changedSinceReview)),
  ("never reviewed", (· == .own .neverReviewed))]

def Standing.label (s : Standing) : String := ((standings.find? (·.2 s)).map (·.1)).getD ""

/-- An item never reviewed itself stands with its file, when the file is accepted as it is now. -/
def standing (own : Status) (file : Option Status) : Standing :=
  match own, file with
  | .neverReviewed, some (.reviewed .accepted) => .throughModule false
  | .neverReviewed, some (.reviewed .acceptedWithChanges) => .throughModule true
  | s, _ => .own s

/-- An artifact with a review of its own, or with none of its file, stands by its own status. -/
theorem standing_own (own : Status) (file : Option Status)
    (h : own ≠ .neverReviewed ∨ file = none) : standing own file = .own own := by
  rcases h with h | rfl
  · cases own <;> first | rfl | exact absurd rfl h
  · cases own <;> rfl

/-- An item stands with its file exactly when it has no review and the file's current content
has an accepting verdict; which of the two is kept, and a rejection is not passed on. -/
theorem standing_throughModule_iff (own : Status) (file : Option Status) (withChanges : Bool) :
    standing own file = .throughModule withChanges ↔
      own = .neverReviewed ∧
        file = some (.reviewed (if withChanges then .acceptedWithChanges else .accepted)) := by
  cases own <;> cases withChanges <;> rcases file with _ | (w | _ | _) <;> try cases w
  all_goals simp [standing]

/-- Every standing an artifact can have is counted in exactly one column of the report. -/
theorem standings_partition (s : Standing) : (standings.filter (·.2 s)).length = 1 := by
  rcases s with (v | _ | _) | b <;> first | cases v | cases b | skip
  all_goals decide

/-- Every `.provn` file under `reviews/`, as paths from `root`. -/
partial def ledgerFiles (root : System.FilePath) (rel : String := "reviews") : IO (Array String) := do
  unless ← (root / rel).isDir do return #[]
  let mut out := #[]
  for e in (← (root / rel).readDir) do
    let p := rel ++ "/" ++ e.fileName
    if ← e.path.isDir then out := out ++ (← ledgerFiles root p)
    else if e.fileName.endsWith ".provn" then out := out.push p
  return out.qsort (· < ·)

/-- The statements of every ledger, and what is wrong with each and with them together. -/
def readLedgers (root : System.FilePath) : IO (Array String × List Statement × List String) := do
  let files ← ledgerFiles root
  let mut all := []
  let mut problems := []
  for f in files do
    match ledgerStatements (← IO.FS.readFile (root / f)) with
    | .error p => problems := problems ++ [s!"{f}: {p}"]
    | .ok ss =>
      all := addNew all ss
      problems := problems ++ (ledgerProblems ss).map fun p => s!"{f}: {p}"
  if problems.isEmpty then
    problems := (violations all).map fun v => s!"the ledgers together: {v}"
  return (files, all, problems)

def statusOf (rs : List Review) (r : Row) : Status := statusIn rs r.artifact ⟨⟨r.method⟩, ⟨r.fingerprint⟩⟩

/-- *Reviewed* is only said of content a review names: some finding of the ledgers is on this
artifact with this fingerprint, method and digest both. Any other content is at best *changed*. -/
theorem statusOf_reviewed {rs : List Review} {r : Row} {v : VerdictValue}
    (h : statusOf rs r = .reviewed v) :
    ∃ rev ∈ rs, ∃ f ∈ rev.findings, f.version.artifact.id = r.artifact ∧
      f.version.fingerprint = ⟨⟨r.method⟩, ⟨r.fingerprint⟩⟩ := by
  unfold statusOf statusIn at h
  simp only at h
  split at h
  · rename_i d ds hd
    have hm : d ∈ List.map (fun x : Time × Finding => (x.1, x.2.value))
        (List.filter (fun x => x.2.version.fingerprint == (⟨⟨r.method⟩, ⟨r.fingerprint⟩⟩ : Fingerprint))
          (rs.flatMap fun rev => (rev.findings.filter (·.version.artifact.id == r.artifact)).map fun f => (rev.ended, f))) := by
      rw [hd]; exact List.mem_cons_self
    obtain ⟨x, hx, -⟩ := List.mem_map.1 hm
    obtain ⟨hx, hfp⟩ := List.mem_filter.1 hx
    obtain ⟨rev, hrev, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hf, ha⟩ := List.mem_filter.1 hf
    exact ⟨rev, hrev, f, hf, by simpa using ha, by simpa using hfp⟩
  · split at h <;> cases h

/-- An item never reviewed itself stands with its file, when the file is accepted as it is now. -/
def standingOf (rs : List Review) (moduleStatus : Std.HashMap String Status) (r : Row) : Standing :=
  standing (statusOf rs r) moduleStatus[r.path]?

/-- A Markdown table of counts: one line per group of rows, one column per standing, and a total. -/
def countTable (head : String) (groups : List (String × List Standing)) : String :=
  let cols := standings.map (·.1) ++ ["total"]
  let line (name : String) (ss : List Standing) : String :=
    "| " ++ " | ".intercalate (name :: (standings.map fun (_, p) => toString (ss.filter p).length) ++ [toString ss.length]) ++ " |\n"
  "| " ++ " | ".intercalate (head :: cols) ++ " |\n|" ++ String.join ((head :: cols).map fun _ => "---|") ++ "\n"
    ++ String.join (groups.map fun (n, ss) => line n ss)
    ++ (if groups.length > 1 then line "**all**" (groups.flatMap (·.2)) else "")

/-- The groups of `xs` by `key`, in order of first appearance. -/
def groupBy {α : Type} (key : α → String) (xs : List α) : List (String × List α) :=
  (xs.map key).eraseDups.map fun k => (k, xs.filter (key · == k))

def topDir (path : String) : String :=
  match path.splitOn "/" with
  | [_] => "(root)"
  | d :: _ => d
  | [] => ""

def status (root : String) (items list : Bool) : IO UInt32 := do
  let (files, ss, problems) ← readLedgers root
  unless problems.isEmpty do
    for p in problems do IO.eprintln s!"FAIL {p}"
    return 64
  let rs := reviews ss
  let modules := (← moduleRows root).toList
  let moduleStatus : Std.HashMap String Status := Std.HashMap.ofList (modules.map fun r => (r.path, statusOf rs r))
  let stand (r : Row) : Standing := if r.decl.isEmpty then .own (statusOf rs r) else standingOf rs moduleStatus r
  let (itemRows, unbuilt) ← if items then itemRows root else pure (#[], #[])
  let itemRows := itemRows.toList
  let rc : UInt32 := if unbuilt.isEmpty then 0 else 1
  for p in unbuilt do IO.eprintln s!"not built from its current source, its items are missing: {p}"
  if list then
    for r in modules ++ itemRows do IO.println s!"{(stand r).label}\t{r.tsv}"
    return rc
  IO.println s!"# Peer-review status\n\n{files.size} ledger(s), {rs.length} review(s), {modules.length} module(s).\n"
  unless unbuilt.isEmpty do
    IO.println s!"{unbuilt.size} file(s) are not built from their current source, so their items are missing below; build every target first.\n"
  IO.println "## Modules\n"
  IO.println (countTable "Directory" ((groupBy (topDir ·.path) modules).map fun (d, g) => (d, g.map stand)))
  if items then
    IO.println "## The four categories\n"
    IO.println (countTable "Category" (categories.map fun c => (c, (itemRows.filter (·.category == c)).map stand)))
    for c in categories do
      IO.println s!"### {c}\n"
      IO.println (countTable "Module" ((groupBy (·.path) (itemRows.filter (·.category == c))).map fun (p, g) => (p, g.map stand)))
  return rc

/-! ## Record -/

structure RecordOpts where
  module? : Option String := none
  declaration? : Option String := none
  reviewer : Option String := none
  verdict : Option VerdictValue := none
  rationale : Option String := none
  commit : String := "HEAD"
  started : Option String := none
  ended : Option String := none

def verdictOf? : String → Option VerdictValue
  | "accepted" => some .accepted
  | "accepted-with-changes" => some .acceptedWithChanges
  | "rejected" => some .rejected
  | _ => none

/-- The standard output of a command that must succeed, without its final newline. -/
def run (cmd : String) (args : Array String) (cwd : String) : IO (Except String String) := do
  let out ← IO.Process.output { cmd, args, cwd := some cwd }
  return if out.exitCode == 0 then .ok out.stdout.trimAscii.toString
    else .error s!"{cmd} {" ".intercalate args.toList}: {out.stderr.trimAscii}"

/-- The namespace of an IRI: up to its last `/` or `#`. -/
def namespaceOf (iri : String) : String :=
  String.ofList (iri.toList.reverse.dropWhile (fun c => c != '/' && c != '#')).reverse

/-- The prefixes a ledger is printed with: the file's own, ours, then one per other reviewer namespace. -/
def ledgerDecls (own : List (String × String)) (rs : List Review) : Prov.N.Decls :=
  let add (ps : List (String × String)) (p : String × String) : List (String × String) :=
    if ps.any (·.2 == p.2) then ps else ps ++ [p]
  let ours := [("provr", provr), ("artifact", artifactNs), ("review", reviewNs), ("method", methodNs),
    ("repository", namespaceOf repositoryIri)]
  let ps := ours.foldl add own
  let agents := (rs.map (namespaceOf ·.reviewer.id)).eraseDups.filter fun n => !ps.any fun p => n.startsWith p.2
  { doc := { prefixes := ps ++ (agents.zipIdx.map fun (n, i) => (s!"agent{own.length + i + 1}", n)) } }

def record (root : String) (o : RecordOpts) : IO UInt32 := do
  let fail (rc : UInt32) (msg : String) : IO UInt32 := do IO.eprintln msg; return rc
  let (some reviewer, some verdict, some rationale) := (o.reviewer, o.verdict, o.rationale)
    | fail 64 usage
  let row? ← match o.module?, o.declaration? with
    | some path, none =>
      if ← System.FilePath.pathExists (System.FilePath.mk root / path) then pure (some (← moduleRow root path)) else pure none
    | none, some name => declarationRowOf root name
    | _, _ => return ← fail 64 usage
  let some row := row? | fail 1 "no such file, or no such declaration with a source range in a file of the package built from its current source"
  let commit ← match ← run "git" #["rev-parse", "--verify", o.commit ++ "^{commit}"] root with
    | .ok c => pure c
    | .error e => return ← fail 64 e
  if let .error _ ← run "git" #["cat-file", "-e", s!"{commit}:{row.path}"] root then
    return ← fail 1 s!"{row.path} is not in {commit}: commit it first"
  if let .error _ ← run "git" #["diff", "--quiet", commit, "--", row.path] root then
    return ← fail 1 s!"{row.path} is not as it is at {commit}: commit or stash the change, or name the commit with --commit"
  let now ← match ← run "date" #["-u", "+%Y-%m-%dT%H:%M:%SZ"] root with
    | .ok t => pure t
    | .error e => return ← fail 64 e
  let file := System.FilePath.mk root / ledgerPath row.path
  let (own, old) ← if ← file.pathExists then
      match Prov.N.parse (← IO.FS.readFile file) with
      | .ok p => pure (p.decls.doc.prefixes, p.doc.statements)
      | .error e => return ← fail 1 s!"{file}: {e}"
    else pure ([], [])
  let base := reviewNs ++ (row.path.dropEnd 5).toString ++ "/"
  let taken := reviewIds old
  let n := ((List.range (taken.length + 1)).map (· + 1)).find? fun n => !taken.contains (base ++ toString n)
  let extent : Extent := if row.decl.isEmpty then .file else .declaration ⟨row.decl⟩
  let artifact : Artifact := ⟨row.artifact, { repository := ⟨repositoryIri⟩, path := ⟨row.path⟩, extent, language := .lean }⟩
  let version := artifact.version ⟨commit⟩ ⟨⟨row.method⟩, ⟨row.fingerprint⟩⟩
  let review := Review.of (base ++ toString (n.getD 1)) ⟨reviewer⟩ ⟨o.started.getD now⟩ ⟨o.ended.getD now⟩
    [⟨version, verdict, ⟨rationale⟩⟩]
  let new := addNew old review.statements
  let problems := ledgerProblems new
  unless problems.isEmpty do
    for p in problems do IO.eprintln s!"FAIL {p}"
    return 1
  let text := Prov.N.print (ledgerDecls own (reviews new)) { statements := new }
  -- what is written must read back as what was meant
  unless (ledgerStatements text).toOption == some new do
    return ← fail 1 "the record does not print as PROV-N that reads back the same; is the reviewer IRI a plain IRI?"
  if let some dir := file.parent then IO.FS.createDirAll dir
  IO.FS.writeFile file text
  IO.println s!"{ledgerPath row.path}: {review.id}"
  IO.println s!"  {row.artifact} at {commit}: {verdict}"
  return 0

/-! ## The command -/

def selfTest : IO UInt32 := do
  let mut rc : UInt32 := 0
  for (msg, want) in sha256Vectors do
    let got := sha256 msg.toUTF8
    if got == want then IO.println s!"ok   sha256 of {msg.length} byte(s)"
    else IO.println s!"FAIL sha256 of {msg.length} byte(s): {got}, expected {want}"; rc := 1
  return rc

structure Opts where
  root : String := "."
  modules : Bool := false
  items : Bool := false
  list : Bool := false
  review : RecordOpts := {}

def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "-r" :: d :: r, o | "--root" :: d :: r, o => parseOpts r { o with root := d }
  | "-M" :: r, o | "--modules" :: r, o => parseOpts r { o with modules := true }
  | "-I" :: r, o | "--items" :: r, o => parseOpts r { o with items := true }
  | "-l" :: r, o | "--list" :: r, o => parseOpts r { o with list := true }
  | "-m" :: p :: r, o | "--module" :: p :: r, o => parseOpts r { o with review.module? := some p }
  | "-d" :: n :: r, o | "--declaration" :: n :: r, o => parseOpts r { o with review.declaration? := some n }
  | "-w" :: i :: r, o | "--reviewer" :: i :: r, o => parseOpts r { o with review.reviewer := some i }
  | "-n" :: t :: r, o | "--rationale" :: t :: r, o => parseOpts r { o with review.rationale := some t }
  | "-c" :: c :: r, o | "--commit" :: c :: r, o => parseOpts r { o with review.commit := c }
  | "-s" :: t :: r, o | "--started" :: t :: r, o => parseOpts r { o with review.started := some t }
  | "-e" :: t :: r, o | "--ended" :: t :: r, o => parseOpts r { o with review.ended := some t }
  | "-v" :: v :: r, o | "--verdict" :: v :: r, o =>
    match verdictOf? v with
    | some v => parseOpts r { o with review.verdict := some v }
    | none => .error s!"unknown verdict: {v}"
  | a :: _, _ => .error s!"unknown or incomplete option: {a}"

def fingerprint (o : Opts) : IO UInt32 := do
  let root : System.FilePath := o.root
  match o.modules, o.items, o.review.module?, o.review.declaration? with
  | true, false, none, none =>
    for r in (← moduleRows root) do IO.println r.tsv
    return 0
  | false, true, none, none =>
    let (rows, unbuilt) ← itemRows root
    for r in rows do IO.println r.tsv
    for p in unbuilt do IO.eprintln s!"not built from its current source, its items are missing: {p}"
    return if unbuilt.isEmpty then 0 else 1
  | false, false, some (path : String), none =>
    unless ← (root / path).pathExists do
      IO.eprintln s!"no such file: {path}"; return 1
    IO.println (← moduleRow root path).tsv; return 0
  | false, false, none, some name =>
    match ← declarationRowOf root name with
    | some r => IO.println r.tsv; return 0
    | none => IO.eprintln s!"no declaration {name} with a source range in a file of the package built from its current source"; return 1
  | _, _, _, _ => IO.eprintln usage; return 64

def main : List String → IO UInt32
  | ["-h"] | ["--help"] => do IO.println usage; return 0
  | ["-V"] | ["--version"] => do IO.println s!"pkc-review {version}"; return 0
  | ["self-test"] => selfTest
  | cmd :: args =>
    match parseOpts args {} with
    | .error e => do IO.eprintln e; IO.eprintln usage; return 64
    | .ok o =>
      match cmd with
      | "fingerprint" => fingerprint o
      | "status" => status o.root o.items o.list
      | "record" => record o.root o.review
      | _ => do IO.eprintln usage; return 64
  | [] => do IO.eprintln usage; return 64

end PkcReview

def main (args : List String) : IO UInt32 := PkcReview.main args
