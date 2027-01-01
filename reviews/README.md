# Peer review of the modules

This directory records who reviewed which module of this repository, at which commit, and with
what verdict. The records are PROV-N documents in the `provr:` vocabulary of
[prov.lean](https://github.com/Open-MBEE/prov.lean) v0.3.0 (its `docs/provr.md` is the reference),
and each is committed under the reviewer's own signature.

| Path | Holds |
|---|---|
| `reviews/REVIEWERS` | The reviewer list: which key signs for which agent. |
| `reviews/<path>.provn` | The ledger of the file `<path>.lean`: the reviews of the file and of its declarations. |
| `tools/review/` | A Lake package of its own that requires prov.lean: `prov-review` and `pkc-review`. |
| `scripts/review.sh` | Builds `tools/review/` and runs either command from the repository root. |

## What is reviewed

An artifact is a file, or one declaration of a file.

| Artifact | IRI | `provr:` locator | Fingerprint method |
|---|---|---|---|
| File | `https://nasa-jpl.github.io/PropertyKindCalculus/artifact/<path>` | `provr:path` | `https://nasa-jpl.github.io/PropertyKindCalculus/ns/review#sha256-module-source-v1`: SHA-256 of the file's bytes |
| Declaration | the file's IRI, `/`, and the declaration's full name (bytes other than letters, digits, `.`, `_`, `-` as `%XX`) | `provr:path` and `provr:declaration` | `https://nasa-jpl.github.io/PropertyKindCalculus/ns/review#sha256-declaration-source-v1`: SHA-256 of the UTF-8 source text of the declaration's range, from its docstring and attributes to its last token |

Every artifact has `provr:repository` `https://github.com/nasa-jpl/PropertyKindCalculus` and
`provr:language` `provr:Lean`. A review is `https://nasa-jpl.github.io/PropertyKindCalculus/review/<path without .lean>/<n>`.
These IRIs are names; nothing is served at them.

The fingerprints are of the source, so an edit to a docstring or a citation is a change: for a
metrology item the docstring carries the definition and where it comes from. Reformatting is a
change too. The file is the default unit of review. A declaration is reviewed on its own when a
reviewer signs off one item rather than the file around it.

## The four categories

The items of the calculus are the corners of the ontological square `Foundations.lean` states, and
what is built on each. An item is a constant whose type is headed by one of these types of the
`PropertyKindCalculus` namespace (`categoryTypes` in `tools/review/PkcReview/Fingerprint.lean`):

| Category | Corner | Also counted |
|---|---|---|
| Kinds | `SortOfSystem` | `Sorted` instances |
| Attributes | `KindOfProperty` | `DimensionedKind`, `DedicatedKind`, `LevelKind`; the kind-algebra edges `ProductKind`, `QuotientKind`, `ReciprocalKind`, `PowerKind`, `RealPowerKind`, `TranscendentalKind`, `ReferenceKind`, `DifferenceKind`, `OrderKind`, `ExtentKind`; `ExaminationPrinciple`, `ExaminationMethod`, `ExaminationProcedure` |
| Substances | `System` (`Object`) | `Component` |
| Modes | `IndividualQuantity` | `IndividualProperty`, `Measurand` |

`pkc-review status --items` reports each item as accepted, accepted with changes, rejected,
changed since review or never reviewed, by its own reviews. An item with no review of its own
whose file is accepted as it now is counts as reviewed *through its module*, and *through its
module, with changes* when the file was accepted with changes; a rejection of the file is not
passed on. That reading is this repository's convention, not a rule of `provr:`.

What the report rests on is proved in `tools/review/`: *reviewed* is only said of an artifact
when a ledger holds a finding with its fingerprint, method and digest both
(`statusOf_reviewed`); an item stands with its file exactly in the two cases above
(`standing_own`, `standing_throughModule_iff`); and every artifact is counted in exactly one
column (`standings_partition`). The comparison itself is prov.lean's `statusIn`.

The SHA-256 is not proved correct. `sha256_vectors` shows only that it gives the published
digest of three messages: the empty one and the two of FIPS 180-4 (`abc`, and the 56-byte one
that takes two blocks), by compiled evaluation. No theorem says it agrees with SHA-256 on any
other input.

## Set up

The tools need the Lean toolchain of `lean-toolchain` and read access to Open-MBEE/prov.lean,
which Lake fetches with your git credentials.

```sh
scripts/review.sh pkc-review self-test        # builds tools/review/, checks the SHA-256
scripts/review.sh prov-review install-hook    # once per clone: verify before every push
```

`prov-review` alone is also in the prov.lean release, for Linux x86-64:

```sh
gh release download v0.3.0 -R Open-MBEE/prov.lean -p 'prov-lean-*-linux-x86_64.tar.gz' -p SHA256SUMS
sha256sum -c SHA256SUMS
mkdir -p ~/.local
tar -xzf prov-lean-v0.3.0-linux-x86_64.tar.gz -C ~/.local --strip-components=1
```

## Become a reviewer

Open a pull request that adds your line to `reviews/REVIEWERS`: your agent IRI (an ORCID or
profile URL), then `ssh` and your signing public key, or `openpgp` and your key's fingerprint. The
list is read at the base of the range being verified, never from the commits under verification,
so your first review goes in a later pull request than the one that lists you.

## Record a review

1. Read the file, or the declaration, at a commit of the branch your review will be merged into.
2. Write the record. The file must be as it is at that commit (`--commit`, default `HEAD`).

   ```sh
   scripts/review.sh pkc-review record --module PropertyKindCalculus/Kind.lean \
     --reviewer https://orcid.org/0000-0000-0000-0000 \
     --verdict accepted --rationale "The definition is VIM 1.2's."
   ```

   `--declaration PropertyKindCalculus.KindOfProperty` records one declaration instead; it needs
   the root package built. `--verdict` is `accepted`, `accepted-with-changes` or `rejected`. The
   record lands in the file's ledger. A ledger can also be written by hand.
3. Commit it signed, one reviewer's records per commit, and nothing but ledgers in the commit.

   ```sh
   git config gpg.format ssh
   git config user.signingkey ~/.ssh/id_ed25519.pub
   git add reviews && git commit -S -m "review: PropertyKindCalculus/Kind.lean"
   ```
4. Verify, then push. The hook runs the second command on every push.

   ```sh
   scripts/review.sh check
   scripts/review.sh prov-review verify origin/main..HEAD
   ```
5. Open a pull request that holds only review commits, and merge it with **a merge commit**.
   Squashing or rebasing rewrites the commit and drops the reviewer's signature; the check on the
   push to `main` then fails.

## Read where things stand

```sh
scripts/review.sh pkc-review status            # every file, by top-level directory
scripts/review.sh pkc-review status --items    # and the four categories, by module (after the build)
scripts/review.sh pkc-review status --list     # one line per artifact, status first
scripts/review.sh pkc-review fingerprint --module PropertyKindCalculus/Kind.lean
```

The last prints the artifact IRI, the method and the fingerprint: the `-a`, `-m` and `-f` of
`prov-review status`, which answers for one artifact and exits 0, 2 or 3.

`--items` and the declaration commands leave out a file edited since it was built, and say so.
For a build restored from Lake's artifact cache they ask Lake, with `lake build --no-build` and
`LAKE_ARTIFACT_CACHE=false`, so the question restores nothing over this repository's build. A
dependency that turns the cache on in its own lakefile (Physlib does) is outside that setting:
Lake may still restore that dependency's modules if they are out of date.

## What checks it

CI is the check that counts: the pre-push hook is local and can be skipped. On a pull request the
workflow checks out the pull request's head with its history, runs `prov-review check` on every
ledger and `prov-review verify origin/<base>..HEAD`. On a push to `main` it verifies the commits
the push added, which is where a squashed review is caught. It also writes the status report to
the run's summary.

`prov-review verify` does not police `reviews/REVIEWERS` itself. `.github/CODEOWNERS` names its
owner; the rule takes effect once branch protection on `main` requires code-owner review.

`check` and `verify` report PROV validity with prov.lean's legacy checker, not the
reference-checked `Document.Valid`.
