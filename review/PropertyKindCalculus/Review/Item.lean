/-
# Reviewable items

One slot of an `IngestContract`, one `KindOfProperty`, one edge between kinds: a `provr:Artifact`
and the fields of its definition, whose SHA-256 is its fingerprint (`REVIEW.md`).
-/

module

public import PropertyKindCalculus.CertifiedIngest
public import PropertyKindCalculus.Review.Sha256
public import Prov.Review.Record

@[expose] public section Blanket

namespace PropertyKindCalculus.Review

open Prov.DM (Id)
open Prov.Review (Artifact Repository FilePath DeclarationName Fingerprint FingerprintMethod Version)

/-! ## Fields and fingerprints -/

/-- One field of a definition: its name and its value as text. -/
structure Field where
  key : String
  value : String
deriving DecidableEq, Repr, Inhabited

/-- What kind of thing an item is. -/
inductive Category where
  /-- One slot of an ingest contract. -/
  | slot
  /-- One kind of property. -/
  | kind
  /-- One direct specialization of a kind by another. -/
  | specialization
  /-- One authored edge of the kind algebra. -/
  | edge
deriving DecidableEq, Repr, Inhabited

def Category.name : Category → String
  | .slot => "slot" | .kind => "kind" | .specialization => "specialization" | .edge => "edge"

instance : ToString Category := ⟨Category.name⟩

/-- A text with its length in UTF-8 bytes before it, so that no two field lists print alike. -/
def framed (s : String) : String := s!"{s.utf8ByteSize}:{s}"

/-- The text a fingerprint is the digest of: the category, then each field as `key=value`,
every part framed by its length. -/
def canonical (category : Category) (fields : List Field) : String :=
  String.join (framed category.name :: fields.map fun f => framed f.key ++ "=" ++ framed f.value)

/-- The namespace of the fingerprint method, `pkcr:` in a ledger. -/
def methodNamespace : String := "https://github.com/nasa-jpl/PropertyKindCalculus/blob/main/REVIEW.md#"

/-- How the fingerprints of this module are computed: SHA-256 of `canonical`. -/
def method : FingerprintMethod := ⟨methodNamespace ++ "sha256-fields"⟩

/-- The fingerprint of a definition given as fields. -/
def fingerprintOf (category : Category) (fields : List Field) : Fingerprint :=
  ⟨method, ⟨Sha256.ofString (canonical category fields)⟩⟩

/-! ## Items -/

/-- Where a client keeps the definition of an item, and under which IRI prefix it names items. -/
structure Origin where
  /-- The prefix of the artifact IRIs, ending in `/` or `#`. -/
  base : Id
  repository : Repository
  path : FilePath
  /-- The declaration holding the definition; the whole file when absent. -/
  declaration : Option DeclarationName := none
deriving DecidableEq, Repr, Inhabited

/-- A reviewable thing: the artifact a ledger names, and the fields of its definition. -/
structure Item where
  category : Category
  /-- What a summary shows for the item. -/
  label : String
  artifact : Artifact
  fields : List Field
deriving DecidableEq, Repr, Inhabited

def Item.fingerprint (i : Item) : Fingerprint := fingerprintOf i.category i.fields

/-- Is `c` written as itself in an IRI segment? -/
def unreserved (c : Char) : Bool := c.isAlphanum || c == '.' || c == '_' || c == '-'

def hexByte (b : UInt8) : String :=
  String.ofList [Sha256.hexDigit (b.toUInt32 >>> 4), Sha256.hexDigit (b.toUInt32 &&& 0xf)]

/-- A text as one IRI segment: every byte outside `unreserved` is percent-encoded. -/
def segment (s : String) : String :=
  String.join (s.toList.map fun c =>
    if unreserved c then c.toString
    else String.join (c.toString.toUTF8.toList.map fun b => "%" ++ (hexByte b).toUpper))

/-- The item of category `c` named by `segments` under the origin's prefix. -/
def Item.of (o : Origin) (c : Category) (segments : List String) (label : String)
    (fields : List Field) : Item :=
  { category := c, label, fields
    artifact :=
      { id := o.base ++ "/".intercalate (c.name :: segments.map segment)
        locator :=
          { repository := o.repository, path := o.path, language := .lean
            extent := match o.declaration with
              | some d => .declaration d
              | none => .file } } }

/-- A field that is written only when it has a value. -/
def optional (key : String) : Option String → List Field
  | some v => [⟨key, v⟩]
  | none => []

/-- One slot of a contract. Everything the slot states is a field, and so is the interface it
belongs to; its position among the slots is not, the contract finds a slot by name. -/
def Item.ofSlot (o : Origin) (c : IngestContract) (s : IngestSlot) : Item :=
  .of o .slot [c.interface, s.name] s!"{c.interface} / {s.name}"
    [⟨"interface", c.interface⟩, ⟨"name", s.name⟩, ⟨"kindId", s.kindId⟩,
     ⟨"admissibility", s.admissibility⟩, ⟨"unitNote", s.unitNote⟩]

/-- The slots of a contract, one item each. -/
def slotItems (o : Origin) (c : IngestContract) : List Item := c.slots.map (Item.ofSlot o c)

def scaleName : ScaleType → String
  | .nominal => "nominal" | .ordinal => "ordinal" | .interval => "interval" | .ratio => "ratio"

/-- A kind, named by the declaration that states it, or by its `id` when the origin names none:
two declarations may share an `id`. `extra` holds what is stated beside `KindOfProperty`. -/
def Item.ofKindFields (o : Origin) (id scale : String) (examPrinciple : Option String)
    (extra : List Field := []) : Item :=
  .of o .kind [(o.declaration.map (·.text)).getD id] id
    ([⟨"id", id⟩, ⟨"scale", scale⟩] ++ optional "examPrinciple" examPrinciple ++ extra)

/-- A kind of property. -/
def Item.ofKind (o : Origin) (k : KindOfProperty) (extra : List Field := []) : Item :=
  .ofKindFields o k.id (scaleName k.scale) k.examPrinciple extra

/-- A direct specialization `child ⊑ parent`, stated by `witness`: a constructor of the edge
relation `relation` an application gives `Specializes`. Kinds are given by `id`. -/
def Item.ofSpecialization (o : Origin) (witness relation child parent : String) : Item :=
  .of o .specialization [witness] s!"{child} ⊑ {parent}"
    [⟨"relation", relation⟩, ⟨"child", child⟩, ⟨"parent", parent⟩]

/-- An authored edge of the kind algebra, stated by `witness`: its family (`product`,
`quotient`, …), the operand kinds in order, the result kind, and a power's exponent. -/
def Item.ofEdge (o : Origin) (witness family : String) (operands : List String)
    (result : Option String) (table : Bool := false) (exponent : Option (Int × Nat) := none) : Item :=
  let label := s!"{family}({", ".intercalate operands})" ++
    (match result with | some r => s!" → {r}" | none => "")
  .of o .edge [witness] label
    ([⟨"family", family⟩] ++ operands.map (⟨"operand", ·⟩) ++ optional "result" result
      ++ [⟨"table", toString table⟩]
      ++ optional "exponent" (exponent.map fun (n, d) => s!"{n}/{d}"))

/-! ## Status -/

/-- An item with where it stands in a ledger. -/
structure Row where
  item : Item
  status : Prov.Review.Status
  /-- The commit the item was last read at, in the review that ended last. -/
  readAt : Option Prov.Review.Commit := none
deriving DecidableEq, Repr, Inhabited

/-- The commit of the last review that read the artifact, whatever its fingerprint then. -/
def lastRead (rs : List Prov.Review.Review) (artifact : Id) : Option Prov.Review.Commit :=
  let read := rs.flatMap fun r =>
    (r.findings.filter (·.version.artifact.id == artifact)).map fun f => (r.ended, f.version.commit)
  (read.foldl (fun best x => match best with
    | none => some x
    | some b => match Prov.Narrative.instant b.1, Prov.Narrative.instant x.1 with
      | some p, some q => if q < p then some b else some x
      | _, _ => some x) none).map (·.2)

/-- Where each item stands against reviews already read from a ledger. -/
def summaryIn (rs : List Prov.Review.Review) (items : List Item) : List Row :=
  items.map fun i =>
    { item := i, status := Prov.Review.statusIn rs i.artifact.id i.fingerprint
      readAt := lastRead rs i.artifact.id }

/-- Where each item stands in a ledger; with no statements, every item is never reviewed. -/
def summary (ledger : List Prov.DM.Statement) (items : List Item) : List Row :=
  summaryIn (Prov.Review.reviews ledger) items

/-- How many items are in each status. -/
structure Counts where
  reviewed : Nat := 0
  changed : Nat := 0
  never : Nat := 0
deriving DecidableEq, Repr, Inhabited

def Counts.total (c : Counts) : Nat := c.reviewed + c.changed + c.never

def counts (rows : List Row) : Counts :=
  rows.foldl (fun c r => match r.status with
    | .reviewed _ => { c with reviewed := c.reviewed + 1 }
    | .changedSinceReview => { c with changed := c.changed + 1 }
    | .neverReviewed => { c with never := c.never + 1 }) {}

instance : ToString Counts := ⟨fun c =>
  s!"{c.total} item(s): {c.reviewed} reviewed, {c.changed} changed since review, {c.never} never reviewed"⟩

/-- The items a reviewer still has to read: changed since review, or never reviewed. -/
def pending (rows : List Row) : List Row :=
  rows.filter fun r => match r.status with | .reviewed _ => false | _ => true

/-- A text as one cell of a Markdown table. -/
def cell (s : String) : String := (s.replace "|" "\\|").replace "\n" " "

/-- The summary as a Markdown table: one row per item, with the fingerprint to review. -/
def table (rows : List Row) : String :=
  "| Category | Item | Status | Read at | Fingerprint | Artifact |\n|---|---|---|---|---|---|\n" ++
  String.join (rows.map fun r =>
    let readAt := match r.readAt with | some c => (c.hash.take 12).toString | none => ""
    s!"| {r.item.category} | {cell r.item.label} | {r.status} | {readAt} | `{r.item.fingerprint.digest.text}` | {cell r.item.artifact.id} |\n")

/-! ## Recording -/

/-- The item as read at `commit`: the version a review records, with the fingerprint of now. -/
def Item.version (i : Item) (commit : Prov.Review.Commit) (previous : Option Id := none) : Version :=
  i.artifact.version commit i.fingerprint previous

/-- A verdict on the item as read at `commit`, for `Prov.Review.Review.of`. -/
def Item.judgment (i : Item) (commit : Prov.Review.Commit) (value : Prov.Review.VerdictValue)
    (rationale : String) (previous : Option Id := none) : Prov.Review.Judgment :=
  ⟨i.version commit previous, value, ⟨rationale⟩⟩

end PropertyKindCalculus.Review

end Blanket
