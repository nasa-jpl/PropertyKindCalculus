module
public import Lean
@[expose] public section
open Lean

/-!
# What a peer review of this package is a review of

A review ledger (`reviews/**/*.provn`, the `provr:` vocabulary of prov.lean) names an artifact and
the fingerprint of the content the reviewer read. prov.lean stores and compares fingerprints; this
module computes them, so that a ledger can answer *reviewed*, *changed since review* or *never
reviewed* for a module of this package or for one declaration in it (`reviews/README.md`).

An artifact is a file (`provr:path`, no extent) or a declaration of it (`provr:path` and
`provr:declaration`). The fingerprint of a file is the SHA-256 of its bytes; of a declaration, the
SHA-256 of the source text of its declaration range, which holds its docstring and attributes: for
a metrology item the docstring carries the definition and its source, so an edit to it is a change.

The items are Lowe's four categories as `Foundations.lean` states them: Kinds (`SortOfSystem`),
Attributes (`KindOfProperty`), Substances (`System`), Modes (`IndividualQuantity`), each with the
declarations built on its corner (`categoryTypes`). The criterion is the index's: a constant whose
type is headed by one of those types.
-/

namespace PkcReview

/-! ## SHA-256 (FIPS 180-4) -/

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def sha256Init : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message with its padding: `0x80`, zeros to 56 modulo 64, then the bit length on 8 bytes. -/
def sha256Pad (bs : ByteArray) : ByteArray := Id.run do
  let bits := bs.size * 8
  let mut out := bs.push 0x80
  while out.size % 64 != 56 do out := out.push 0
  for i in [0:8] do out := out.push (UInt8.ofNat (bits >>> (8 * (7 - i))))
  return out

/-- One block of 64 bytes at `off`, folded into the state. -/
def sha256Block (h : Array UInt32) (m : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for t in [0:16] do
    let b (i : Nat) : UInt32 := (m.get! (off + 4 * t + i)).toUInt32
    w := w.push ((b 0 <<< 24) ||| (b 1 <<< 16) ||| (b 2 <<< 8) ||| b 3)
  for t in [16:64] do
    let x := w[t - 15]!; let y := w[t - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[t - 16]! + s0 + w[t - 7]! + s1)
  let mut a := h[0]!; let mut b := h[1]!; let mut c := h[2]!; let mut d := h[3]!
  let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut k := h[7]!
  for t in [0:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := k + s1 + ch + sha256K[t]! + w[t]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let mj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + mj
    k := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + k]

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

/-- The digest as 64 lowercase hexadecimal digits. -/
def sha256 (bs : ByteArray) : String := Id.run do
  let m := sha256Pad bs
  let mut h := sha256Init
  for i in [0:m.size / 64] do h := sha256Block h m (64 * i)
  let mut out : List Char := []
  for x in h do
    for i in [0:8] do out := hexDigit ((x.toNat >>> (4 * (7 - i))) % 16) :: out
  return String.ofList out.reverse

/-- The vectors of FIPS 180-4 (one and two blocks) and the empty message. -/
def sha256Vectors : List (String × String) := [
  ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
  ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
  ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
   "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")]

/-- The implementation gives the published digest of these three messages, by compiled evaluation.
It says nothing of any other input. -/
theorem sha256_vectors : sha256Vectors.all (fun v => sha256 v.1.toUTF8 == v.2) = true := by
  native_decide

/-! ## Naming an artifact -/

/-- `provr:repository` of every artifact of this package. -/
def repositoryIri : String := "https://github.com/nasa-jpl/PropertyKindCalculus"

/-- The namespace of artifact IRIs: an artifact is this, then its path. -/
def artifactNs : String := "https://nasa-jpl.github.io/PropertyKindCalculus/artifact/"

/-- The namespace of the fingerprint methods. -/
def methodNs : String := "https://nasa-jpl.github.io/PropertyKindCalculus/ns/review#"

/-- `provr:fingerprintMethod` of a file: SHA-256 of its bytes. -/
def moduleMethod : String := methodNs ++ "sha256-module-source-v1"

/-- `provr:fingerprintMethod` of a declaration: SHA-256 of the text of its declaration range. -/
def declarationMethod : String := methodNs ++ "sha256-declaration-source-v1"

/-- The artifact of a file, by its path from the repository root. -/
def moduleArtifact (path : String) : String := artifactNs ++ path

/-- The namespace of review IRIs: a review is this, its file's path without `.lean`, and a number. -/
def reviewNs : String := "https://nasa-jpl.github.io/PropertyKindCalculus/review/"

/-- A name inside an IRI: letters, digits, `.`, `_` and `-` as they are, any other byte as `%XX`. -/
def pctEncode (s : String) : String :=
  String.ofList (s.toUTF8.toList.flatMap fun b =>
    let c := Char.ofNat b.toNat
    if c.isAlphanum || c == '.' || c == '_' || c == '-' then [c]
    else ['%', (hexDigit (b.toNat / 16)).toUpper, (hexDigit (b.toNat % 16)).toUpper])

/-- The artifact of a declaration: its file's artifact, then the declaration's full name. -/
def declarationArtifact (path decl : String) : String := artifactNs ++ path ++ "/" ++ pctEncode decl

/-- The ledger of a file: `reviews/`, then its path with `.provn` for `.lean`. -/
def ledgerPath (path : String) : String :=
  "reviews/" ++ (if path.endsWith ".lean" then (path.dropEnd 5).toString else path) ++ ".provn"

/-! ## The files -/

/-- Every `.lean` file under `dir`, as paths from `root`, skipping directories named `.…`. -/
partial def leanFiles (root : System.FilePath) (rel : String := "") : IO (Array String) := do
  let dir := if rel.isEmpty then root else root / rel
  let mut out := #[]
  for e in (← dir.readDir) do
    if e.fileName.startsWith "." then continue
    let p := if rel.isEmpty then e.fileName else rel ++ "/" ++ e.fileName
    if ← e.path.isDir then out := out ++ (← leanFiles root p)
    else if e.fileName.endsWith ".lean" then out := out.push p
  return out.qsort (· < ·)

/-- One row of the report: an artifact with the fingerprint of its content now. -/
structure Row where
  /-- `module`, or one of the four categories. -/
  category : String
  /-- The declaration's name; empty for a file. -/
  decl : String
  path : String
  artifact : String
  method : String
  fingerprint : String
deriving Inhabited, Repr

def Row.tsv (r : Row) : String :=
  "\t".intercalate [r.category, r.decl, r.path, r.artifact, r.method, r.fingerprint]

def moduleRow (root : System.FilePath) (path : String) : IO Row := do
  let bytes ← IO.FS.readBinFile (root / path)
  return { category := "module", decl := "", path, artifact := moduleArtifact path,
           method := moduleMethod, fingerprint := sha256 bytes }

def moduleRows (root : System.FilePath) : IO (Array Row) := do
  (← leanFiles root).mapM (moduleRow root)

/-! ## The four categories -/

/-- Each category with the types whose inhabitants belong to it, by the type's last name component
under `PropertyKindCalculus`: the corner of the square first, then what is built on it. -/
def categoryTypes : List (String × List String) := [
  ("Kinds", ["SortOfSystem", "Sorted"]),
  ("Attributes", ["KindOfProperty", "DimensionedKind", "DedicatedKind", "LevelKind",
    "ProductKind", "QuotientKind", "ReciprocalKind", "PowerKind", "RealPowerKind", "TranscendentalKind",
    "ReferenceKind", "DifferenceKind", "OrderKind", "ExtentKind",
    "ExaminationPrinciple", "ExaminationMethod", "ExaminationProcedure"]),
  ("Substances", ["System", "Object", "Component"]),
  ("Modes", ["IndividualQuantity", "IndividualProperty", "Measurand"])]

def categories : List String := categoryTypes.map (·.1)

/-- The category of a constant of this type: the type is closed and headed by a listed type. -/
def categoryOf (type : Expr) : Option String :=
  match type.getAppFn with
  | .const (.str ns last) _ =>
    if ns.getRoot == `PropertyKindCalculus then
      (categoryTypes.find? (·.2.contains last)).map (·.1)
    else none
  | _ => none

/-- Top-level directories whose files are programs or another package, not modules to import. -/
def programDirs : List String := ["tools", "apps", "scripts", "blueprint", "linked-equations", "review"]

#guard programDirs.contains "linked-equations"
#guard programDirs.contains "review"

/-- The module names a file may have: under its top-level directory as source root, or the root. -/
def moduleCandidates (path : String) : List Name :=
  let parts := ((path.dropEnd 5).toString.splitOn "/")
  let name (ps : List String) : Name := ps.foldl (fun n p => .str n p) .anonymous
  (if parts.length > 1 then [name parts.tail] else []) ++ [name parts]

/-- The text of `lines` from `(l₁, c₁)` to `(l₂, c₂)`: lines from 1, columns in code points from 0. -/
def rangeText (lines : Array String) (l₁ c₁ l₂ c₂ : Nat) : String :=
  let piece (l : Nat) : String :=
    let cs := (lines.getD (l - 1) "").toList
    let cs := if l == l₂ then cs.take c₂ else cs
    String.ofList (if l == l₁ then cs.drop c₁ else cs)
  "\n".intercalate ((List.range (l₂ + 1 - l₁)).map fun i => piece (l₁ + i))

/-- What a build's trace says of its source: it names the source's hash, it is of a build restored
from Lake's cache (which names no input), or neither. -/
inductive TraceSays where
  | current | restored | stale
deriving DecidableEq

def traceSays (olean source : System.FilePath) : IO TraceSays := do
  let trace := olean.withExtension "trace"
  unless ← trace.pathExists do return .stale
  let h := (mixHash 1723 (hash (← IO.FS.readFile source).crlfToLf)).toNat
  let hex := String.ofList (Nat.toDigits 16 h)
  let text ← IO.FS.readFile trace
  if (text.splitOn ("\"" ++ "".pushn '0' (16 - hex.length) ++ hex ++ "\"")).length > 1 then return .current
  return if (text.splitOn "\"synthetic\": true").length > 1 then .restored else .stale

/-- Whether Lake holds every module of `mods` up to date. It is asked without building and with
its artifact cache off, so that the question restores nothing over the package's build. -/
def lakeUpToDate (root : System.FilePath) (mods : Array Name) : IO Bool := do
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let args := #["build", "--no-build"] ++ mods.map (s!"+{·}")
  let env := #[("LAKE_ARTIFACT_CACHE", some "false")]
  return (← IO.Process.output { cmd := lake, args, cwd := some root.toString, env }).exitCode == 0

/-- The environment of every module built from its current source, the file of each, and the files left out.
A declaration's range is read from the build, so it locates nothing in a source edited since. -/
unsafe def loadPackage (root : System.FilePath) : IO (Environment × Std.HashMap Name String × Array String) := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let sp ← searchPathRef.get
  let mut fileOf : Std.HashMap Name String := {}
  let mut restored : Array (Name × String) := #[]
  let mut unbuilt := #[]
  for path in (← leanFiles root) do
    if programDirs.contains ((path.splitOn "/").headD "") || !path.contains '/' then continue
    let mut found := false
    for n in moduleCandidates path do
      if !found then
        if let some olean ← sp.findWithExt "olean" n then
          if ← olean.pathExists then
            match ← traceSays olean (root / path) with
            | .current => fileOf := fileOf.insert n path; found := true
            | .restored => restored := restored.push (n, path); found := true
            | .stale => pure ()
    unless found do unbuilt := unbuilt.push path
  -- one question to Lake for all the restored builds; one each only when some are out of date
  let allCurrent ← if restored.isEmpty then pure true else lakeUpToDate root (restored.map (·.1))
  for (n, path) in restored do
    if allCurrent || (← lakeUpToDate root #[n]) then fileOf := fileOf.insert n path
    else unbuilt := unbuilt.push path
  let imports := (fileOf.toArray.map (·.1)).qsort (·.toString < ·.toString)
  let env ← importModules (imports.map fun n => { module := n }) {} (trustLevel := 0) (loadExts := true)
  return (env, fileOf, unbuilt)

/-- The row of a declaration, when it has a source range in a file of the package. -/
def declarationRow (root : System.FilePath) (env : Environment) (fileOf : Std.HashMap Name String)
    (category : String) (n : Name) : IO (Option Row) := do
  let some idx := env.getModuleIdxFor? n | return none
  let some path := fileOf[env.header.moduleNames[idx.toNat]!]? | return none
  let ctx : Core.Context := { fileName := "<review>", fileMap := default }
  let (ranges?, _) ← (findDeclarationRanges? n : CoreM _).toIO ctx { env }
  let some ranges := ranges? | return none
  let r := ranges.range
  let lines := ((← IO.FS.readFile (root / path)).splitOn "\n").toArray
  let text := rangeText lines r.pos.line r.pos.column r.endPos.line r.endPos.column
  return some { category, decl := n.toString, path, artifact := declarationArtifact path n.toString,
                method := declarationMethod, fingerprint := sha256 text.toUTF8 }

unsafe def itemRowsUnsafe (root : System.FilePath) : IO (Array Row × Array String) := do
  let (env, fileOf, unbuilt) ← loadPackage root
  let mut rows := #[]
  for (n, info) in env.constants.toList do
    if n.isInternal then continue
    let some category := categoryOf info.type | continue
    if let some row ← declarationRow root env fileOf category n then rows := rows.push row
  return (rows.qsort fun a b => a.path < b.path || (a.path == b.path && a.decl < b.decl), unbuilt)

/-- The four-category items of the built package, and the files that have no build output. -/
@[implemented_by itemRowsUnsafe] opaque itemRows (root : System.FilePath) : IO (Array Row × Array String)

unsafe def declarationRowUnsafe (root : System.FilePath) (decl : String) : IO (Option Row) := do
  let (env, fileOf, _) ← loadPackage root
  let n := decl.toName
  let some info := env.find? n | return none
  declarationRow root env fileOf ((categoryOf info.type).getD "declaration") n

/-- One declaration of the built package, of a category or not. -/
@[implemented_by declarationRowUnsafe] opaque declarationRowOf (root : System.FilePath) (decl : String) : IO (Option Row)

end PkcReview
