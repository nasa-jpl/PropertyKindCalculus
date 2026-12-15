/-
# Validation probes — peer-review tracking

A two-slot contract through the three statuses: never reviewed, reviewed, and changed since
review after a slot edit. `review/tests/fixtures/review/sample.provn` is the ledger of its one review.
-/

module

public import PropertyKindCalculusReview
meta import PropertyKindCalculusReview

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.Review

open PropertyKindCalculus PropertyKindCalculus.Review
open Prov.Review (Status)

-- SHA-256 on the FIPS 180-4 vectors: the empty message, one block, two blocks.
#guard Sha256.ofString "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Sha256.ofString "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard Sha256.ofString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
  == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

/-! ## A contract, its kinds and their edges -/

namespace Probe

def moistureK : KindOfProperty := { id := "review probe volumetric moisture", scale := .ratio }
def depthK : KindOfProperty := { id := "review probe depth", scale := .ratio, examPrinciple := some "vertical" }
def columnK : KindOfProperty := { id := "review probe column water", scale := .ratio }

/-- The specialization relation of the probe: one direct edge. -/
inductive Edge : KindOfProperty → KindOfProperty → Prop
  | depth_column : Edge depthK columnK

theorem moisture_depth_column : ProductKind moistureK depthK columnK := ProductKind.ofRatio _ _ _

def contract : IngestContract where
  interface := "review-probe-npy"
  slots := [
    IngestContract.slot moistureK "VSM" "unit-interval range check" "m3/m3",
    IngestContract.slot depthK "DEPTH" "positive, by construction" "meters"]

end Probe

open Probe

/-- The same contract after an edit to the prose of its first slot. -/
def edited : IngestContract :=
  { contract with slots := contract.slots.map fun s =>
      if s.name == "VSM" then { s with admissibility := "range check against the porosity" } else s }

def origin : Origin :=
  { base := "http://example.org/review/", repository := ⟨"https://example.org/git/probe"⟩,
    path := ⟨"Probe/Contract.lean"⟩, declaration := some ⟨"Probe.contract"⟩ }

def slots : List Item := slotItems origin contract
def vsm : Item := Item.ofSlot origin contract contract.slots[0]!
def vsmEdited : Item := Item.ofSlot origin edited edited.slots[0]!

-- One item per slot, named by the interface and the slot.
#guard slots.map (·.artifact.id) ==
  ["http://example.org/review/slot/review-probe-npy/VSM", "http://example.org/review/slot/review-probe-npy/DEPTH"]
-- An edit to a prose field is another fingerprint of the same artifact; the other slot keeps its own.
#guard vsmEdited.artifact == vsm.artifact && vsmEdited.fingerprint != vsm.fingerprint
#guard (slotItems origin edited)[1]! == slots[1]!
-- Every field is in the fingerprint: the unit note, the kind, the interface.
#guard (Item.ofSlot origin contract { contract.slots[0]! with unitNote := "percent" }).fingerprint != vsm.fingerprint
#guard (Item.ofSlot origin contract { contract.slots[0]! with kindId := depthK.id }).fingerprint != vsm.fingerprint
#guard (Item.ofSlot origin { contract with interface := "other" } contract.slots[0]!).fingerprint != vsm.fingerprint
-- The framing keeps field boundaries: moving text between two fields changes the fingerprint.
#guard fingerprintOf .slot [⟨"a", "xy"⟩, ⟨"b", ""⟩] != fingerprintOf .slot [⟨"a", "x"⟩, ⟨"b", "y"⟩]
-- A kind's fingerprint reads its scale and its examination principle.
#guard (Item.ofKind origin { depthK with examPrinciple := none }).fingerprint != (Item.ofKind origin depthK).fingerprint
#guard (Item.ofKind origin { depthK with scale := .interval }).fingerprint != (Item.ofKind origin depthK).fingerprint
-- An identifier is one IRI segment whatever it holds.
#guard (Item.ofKind { origin with declaration := none } moistureK).artifact.id
  == "http://example.org/review/kind/review%20probe%20volumetric%20moisture"
-- A kind is named by its declaration when there is one: two declarations may share an `id`.
#guard (Item.ofKind origin moistureK).artifact.id == "http://example.org/review/kind/Probe.contract"

/-! ## The three statuses -/

def reviewer : Prov.Review.Reviewer := ⟨"http://example.org/agent/reviewer-a"⟩
def commit : Prov.Review.Commit := ⟨"1111111111111111111111111111111111111111"⟩

/-- Reviewer A reads the first slot, and nothing else. -/
def first : Prov.Review.Review :=
  .of "http://example.org/review/record/1" reviewer ⟨"2025-03-01T09:00:00Z"⟩ ⟨"2025-03-01T09:40:00Z"⟩
    [vsm.judgment commit .accepted "The range is the physical one."]

def ledger : List Prov.DM.Statement := Prov.Review.ledger [first]

-- An empty ledger: everything is never reviewed.
#guard (summary [] slots).map (·.status) == [.neverReviewed, .neverReviewed]
#guard counts (summary [] slots) == { never := 2 }
-- After the review: the slot read is reviewed, at the commit it was read at; the other is not.
#guard (summary ledger slots).map (·.status) == [.reviewed .accepted, .neverReviewed]
#guard (summary ledger slots).map (·.readAt) == [some commit, none]
-- After the edit: the reviewed slot is changed since review.
#guard (summary ledger (slotItems origin edited)).map (·.status) == [.changedSinceReview, .neverReviewed]
#guard toString (counts (summary ledger (slotItems origin edited)))
  == "2 item(s): 0 reviewed, 1 changed since review, 1 never reviewed"
#guard (pending (summary ledger slots)).map (·.item.label) == ["review-probe-npy / DEPTH"]
-- The recorded version holds both the content fingerprint and the commit.
#guard (vsm.version commit).fingerprint == vsm.fingerprint && (vsm.version commit).commit == commit
-- The table has a header, a separator and one row per item.
#guard ((table (summary ledger slots)).splitOn "\n").length == 5
#guard ((table (summary ledger slots)).splitOn "| reviewed (provr:Accepted) | 111111111111 |").length == 2

/-! ## The ledger file -/

def namespaces : Prov.N.Decls := decls [("ex", "http://example.org/"), ("git", "https://example.org/git/")]

/-- The ledger file `prov-review check` is run on. -/
def sample : String := include_str "fixtures/review/sample.provn"

-- Recording the review in an empty file gives the fixture, and the fixture reads back as the ledger.
#guard (record namespaces "" first).toOption == some sample
#guard (statementsOf sample).toOption == some ledger
#guard Prov.Review.violations ledger == []
-- Recording it again changes nothing: a ledger is a set of statements.
#guard (record namespaces sample first).toOption == some sample
-- A second review of the edited slot is added to the file, and the slot is reviewed again.
def second : Prov.Review.Review :=
  .of "http://example.org/review/record/2" reviewer ⟨"2025-04-01T09:00:00Z"⟩ ⟨"2025-04-01T09:10:00Z"⟩
    [vsmEdited.judgment ⟨"2222222222222222222222222222222222222222"⟩ .acceptedWithChanges "Cite the porosity source."
      (previous := some (vsm.version commit).id)]
#guard match record namespaces sample second with
  | .ok text => ((statementsOf text).toOption.map fun ss => (summary ss (slotItems origin edited)).map (·.status))
      == some [.reviewed .acceptedWithChanges, .neverReviewed]
  | .error _ => false
-- A file that is not PROV-N is refused, not read as empty.
#guard (statementsOf "document").toOption.isNone

/-! ## The items of an environment -/

open Lean in
run_meta do
  let cfg : Harvest.Config :=
  -- the build runs in `review/` or in the repository root (`lake -d review build`)
    { base := "http://example.org/review/", repository := ⟨"https://example.org/git/probe"⟩,
      pathOf := Harvest.sourceUnder ["tests", "review/tests"] }
  let (items, warnings) ← Harvest.items cfg #[`PropertyKindCalculus.Tests.Review.Probe]
  unless warnings.isEmpty do throwError "the harvest skipped declarations: {warnings}"
  let labels (c : Category) := (items.filter (·.category == c)).map (·.label)
  unless labels .slot == ["review-probe-npy / DEPTH", "review-probe-npy / VSM"] do
    throwError "the slots of `contract` and no other: {labels .slot}"
  unless labels .kind == [columnK.id, depthK.id, moistureK.id] do throwError "three kinds: {labels .kind}"
  unless labels .specialization == [s!"{depthK.id} ⊑ {columnK.id}"] do
    throwError "one specialization: {labels .specialization}"
  unless labels .edge == [s!"product({moistureK.id}, {depthK.id}) → {columnK.id}"] do
    throwError "one edge: {labels .edge}"
  let harvested := items.filter (·.category == .slot)
  unless harvested.all (fun i => i.artifact.locator.path.text.endsWith "tests/PropertyKindCalculusReviewTests.lean") do
    throwError "the slots are located in this file: {harvested.map (·.artifact.locator.path.text)}"
  -- a harvested kind and the same kind built by hand have one fingerprint
  let some depth := items.find? (·.label == depthK.id) | throwError "no depth kind"
  unless depth.fingerprint == (Item.ofKind origin depthK).fingerprint do
    throwError "the harvested kind and `Item.ofKind` disagree"
  -- `edited` states the same slots otherwise: a scope holding both contracts reports the clash
  let (_, clash) ← Harvest.items cfg #[`PropertyKindCalculus.Tests.Review]
  unless clash.size == 1 && clash.all (·.startsWith "http://example.org/review/slot/review-probe-npy/VSM: declared twice") do
    throwError "one slot is declared twice with different content: {clash}"

end PropertyKindCalculus.Tests.Review

end Blanket
