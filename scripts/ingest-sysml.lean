import PropertyKindCalculus.Interchange
import PropertyKindCalculus.Iso80000
open Lean PropertyKindCalculus.Interchange

/-! Read PKC DSL models from OpenSysML's API element form and write each as a Lean module
the kernel re-checks. `PKC_INGEST` names the `.api.json` files (comma-separated; each as
`sysml -convert api-json sysml/PKC.sysml <model>.sysml` writes it); each becomes
`.lake/build/sysml/Generated/<Package>.lean` beside its `PkcModel` JSON, with the citations
the environment cannot honour reported (the script imports the ISO 80000 catalogue; import more
libraries here for models citing them). A model with formulas also gets
`<Package>.bearers.txt`, the same-system verdict on each, printed too, and each a theorem of
the generated module; with `PKC_BEARERS=strict` a verdict that is not an acceptance fails the
run. `scripts/ingest-sysml.sh` runs the whole path. -/

/-- Ingest one element list; returns the generated module's path, or `none` when a citation
could not be verified (the module is still written, for inspection, but not reported as
checkable). -/
def ingest (path : String) : MetaM (Option String) := do
  let text ← IO.FS.readFile path
  match ApiJson.read text with
  | .error e => throwError "{path}: {e}"
  | .ok (m, warnings) =>
    for w in warnings do IO.eprintln s!"{path}: {w}"
    IO.FS.createDirAll ".lake/build/sysml/Generated"
    let stem := EmitLean.ident m.packageName
    let lean := s!".lake/build/sysml/Generated/{stem}.lean"
    IO.FS.writeFile lean (EmitLean.emit m)
    IO.FS.writeFile s!".lake/build/sysml/Generated/{stem}.pkc.json" m.toJsonString
    let report := Bearers.report m
    unless report.isEmpty do
      IO.FS.writeFile s!".lake/build/sysml/Generated/{stem}.bearers.txt" ("\n".intercalate (report.map (·.render)) ++ "\n")
      IO.println s!"bearers of {m.packageName} ({report.length} formula(s)):"
      for line in report do IO.println s!"  {line.render}"
    let missing ← Harvest.unverifiedCitations m
    for x in missing do IO.eprintln s!"{path}: {x}"
    IO.println s!"wrote {lean}: {m.kinds.length} kind(s), {m.edges.length} edge(s), \
      {m.modules.length} module(s), {m.relations.length} relation(s), \
      {m.requirements.length} requirement(s), {m.tapes.length} tape(s), \
      {m.tapeMatches.length} match(es); {missing.length} unverified citation(s)"
    -- every verdict is reported; a caller that wants a model with nothing rejected and
    -- nothing undecided asks for it (`PKC_BEARERS=strict`)
    let unaccepted := Bearers.unaccepted m
    unless unaccepted.isEmpty do
      IO.eprintln s!"{path}: {unaccepted.length} formula(s) not accepted by the same-system rule: \
        {unaccepted.map (·.name.name)}"
      if (← IO.getEnv "PKC_BEARERS") == some "strict" then
        throwError "{path}: PKC_BEARERS=strict, and the same-system rule does not accept every formula"
    return if missing.isEmpty then some lean else none

/-! The generated paths are written to `PKC_INGEST_OUT` (one per line) for the shell driver
to check; an unverified citation fails the run. -/
run_meta do
  let some spec ← IO.getEnv "PKC_INGEST"
    | throwError "set PKC_INGEST to the api-json file(s) to ingest (comma-separated)"
  let mut generated : Array String := #[]
  let mut failed : Array String := #[]
  for p in spec.splitOn "," do
    unless p.isEmpty do
      match ← ingest p with
      | some lean => generated := generated.push lean
      | none => failed := failed.push p
  if let some out ← IO.getEnv "PKC_INGEST_OUT" then
    IO.FS.writeFile out (String.intercalate "\n" generated.toList ++ "\n")
  unless failed.isEmpty do
    throwError "unverified citations in {failed}; the generated module(s) were written but not checked"
