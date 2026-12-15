| The `Review` library here (`review/`, a Lake package of its own) |# Peer review

Everything a model states about its measurements is reviewed by a person, one item at a time, and
this repository tracks which items have been read and whether they have changed since. The
records are [PROV](https://www.w3.org/TR/prov-overview/) data in the `provr:` vocabulary of
[prov.lean](https://github.com/Open-MBEE/prov.lean) (`docs/provr.md` there), and the reviewer of
a record is authenticated by the signed git commit that adds it.

| Layer | Does |
|---|---|
| prov.lean (`Prov.Review`, `prov-review`) | Stores and compares fingerprints, derives a status, verifies that a review commit is signed by its reviewer. |
| The `Review` library here (`review/`) | Says what the reviewable items of a model are, computes their fingerprints, and summarizes their status. |
| A client package | Lists its own items with that library and keeps its own ledger. |

## What is reviewed

| Category | One item is | Its fields |
|---|---|---|
| `slot` | One `IngestSlot` of an `IngestContract` | `interface` of the contract, `name`, `kindId`, `admissibility`, `unitNote` |
| `kind` | One declaration of a `KindOfProperty`, a `DimensionedKind` or a `CataloguedKind` | `id`, `scale`, `examPrinciple`, and what the richer declarations state: `dimension`, `standardRef`, `standardTitle`, `catalogueItem`, `symbol`, `coherentUnit` |
| `specialization` | One constructor `E a b` of an edge relation given to `Specializes` | the relation, the child kind, the parent kind |
| `edge` | One authored witness of the kind algebra (`ProductKind`, `QuotientKind`, `ReciprocalKind`, `PowerKind`, `RealPowerKind`, `TranscendentalKind`, `ReferenceKind`, `DifferenceKind`) | the family, the operand kinds in order, the result kind, whether it is a table entry, a power's exponent |

The grain is the slot, not the contract: a contract with five slots is five items, and an edit to
one slot leaves the other four reviewed. A slot's position in its contract is not a field, since
a contract finds a slot by name.

Each item is a `provr:Artifact` whose IRI is the client's prefix, the category, and a name: the
interface and slot name for a slot, the declaration name for a kind, a specialization or an edge.
Its locator is the repository, the source file and the declaration.

<a id="sha256-fields"></a>
## The fingerprint

The fingerprint of an item is the SHA-256 of its fields, so that **any** edit to the definition,
a prose field such as `admissibility` or `unitNote` included, gives another fingerprint and makes
the review stale. The method is named `…/REVIEW.md#sha256-fields` (`pkcr:sha256-fields` in a
ledger) and is:

1. Write a text `s` as its length in UTF-8 bytes, a colon, and `s`: `4:slot`.
2. Write the category that way, then each field in the order of the table above as the key, `=`
   and the value, both written that way. A field without a value is left out.
3. Take the SHA-256 of the UTF-8 bytes of the result, as 64 lowercase hexadecimal digits.

The lengths keep field boundaries, so no two different definitions give the same text. The
fingerprint does not read the source text: reformatting a declaration or editing a comment beside
it changes nothing, and a change of the value does, wherever it was made.

A reviewed version records this fingerprint **and** the git commit the item was read at
(`provr:fingerprint`, `provr:commit`). The fingerprint decides the status; the commit says where
to read what the reviewer read.

## Status

| Status | Means |
|---|---|
| reviewed | A review in the ledger holds a verdict on a version with the item's current fingerprint. |
| changed since review | A review read the item, with another fingerprint. |
| never reviewed | No review read it. |

`summary ledger items` gives one `Row` per item (the item, its status, the commit it was last read
at), `counts` the totals, `pending` the rows still to review, and `table` a Markdown table. With
an empty ledger every item is never reviewed.

For this repository:

```sh
lake build Dimension Iso80000
scripts/gen-package-overrides.sh --target review --exclude PropertyKindCalculus  # reuse the root's dependencies
lake -d review build
lake -d review env lean scripts/review-status.lean                       # the counts per category
REVIEW_TABLE=pending lake -d review env lean scripts/review-status.lean  # the table of what is left to review
```

The scope is every declaration under `PropertyKindCalculus` of the core library, the dimension
layer and the ISO/IEC 80000 catalogue, in the modules the script imports. A catalogue entry and
the kind it cites are two items: each is read from its own declaration. Nothing has been reviewed yet: `reviews/pkc.provn` is empty.

## In a client package

The `Review` library is in `review/`, a Lake package of its own: it requires prov.lean, which is
not publicly available yet, and the root package does not. A client requires both packages,

```lean
require PropertyKindCalculusReview from git
  "https://github.com/nasa-jpl/PropertyKindCalculus" @ "<rev>" / "review"
```

lists its items, and keeps its own ledger under its own `reviews/`. Either it names its items:

```lean
import PropertyKindCalculusReview
open PropertyKindCalculus.Review

def origin : Origin :=
  { base := "https://example.org/my-model/review/", repository := ⟨"https://example.org/my-model"⟩,
    path := ⟨"MyModel/Ingest.lean"⟩, declaration := some ⟨"MyModel.contract"⟩ }

def items : List Item := slotItems origin MyModel.contract
```

or it reads them from the environment, as `scripts/review-status.lean` does, with
`Harvest.items config #[`MyModel]`: every `IngestContract` constant, kind, specialization and
algebra edge declared under the namespace, located in the source directories the configuration
names. A declaration that cannot be read as an item is returned as a warning.

`review/tests/PropertyKindCalculusReviewTests.lean` is a complete small example: a two-slot
contract through the three statuses, and the ledger file `review/tests/fixtures/review/sample.provn`.

## Recording a review

A reviewer writes the record in Lean and never PROV-N by hand:

```lean
def review : Prov.Review.Review :=
  .of "https://example.org/my-model/review/record/1" ⟨"https://example.org/agent/reviewer-a"⟩
    ⟨"2025-03-01T09:00:00Z"⟩ ⟨"2025-03-01T09:40:00Z"⟩
    [item.judgment ⟨"<the 40 hexadecimal digits of the commit read>"⟩ .accepted "Why it is right."]
```

`record (decls prefixes) text review` returns the ledger file `text` with the review added, or an
error when the result would break a `provr:` rule; `decls` declares `provr:`, `pkcr:` and the
prefixes given for the IRIs the record uses. Check the file before committing it:

```sh
lake exe prov-review check reviews/*.provn
```

## Who may record a review

The procedure is the one [`reviews/README.md`](reviews/README.md) gives for the reviews of
modules, and the same checks apply: the ledgers of both live under `reviews/`, the reviewer list
is `reviews/REVIEWERS`, a review is committed signed by its reviewer (`git commit -S`, one
reviewer per commit), `prov-review verify` runs in the `pre-push` hook and in CI, and a branch
with review commits is merged without squashing. `reviews/pkc.provn` is the ledger of the items
of this document; `reviews/<path>.provn` is the ledger of the module `<path>.lean`.

The two are complementary. A module review fingerprints source text, so reformatting a file makes
it stale; an item review fingerprints what a slot, a kind or an edge states, wherever and however
it is written, and is what a client package reuses for its own model.
