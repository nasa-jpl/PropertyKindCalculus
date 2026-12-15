import Lake
open Lake DSL

/-!
# Peer-review tracking of PropertyKindCalculus models, on prov.lean (`REVIEW.md`)

A Lake package of its own, so that the root package and whoever requires it never resolve the
`require` of prov.lean, which is not publicly available yet. It gives the `Review` library: the
reviewable items of a model, their fingerprints and their status in a `provr:` ledger. A client
that tracks reviews requires this package (`subDir` `review`) beside the root one.
-/

package «PropertyKindCalculusReview» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩]
  requiresModuleSystem := true

require «PropertyKindCalculus» from ".."

-- Pinned to a prov.lean release tag, a version line of its own (`Tools.DocPins.ownVersionLine`);
-- it requires no other package. Resolving this package needs read access to prov.lean.
require prov from git
  "https://github.com/Open-MBEE/prov.lean.git" @
  "v0.14.0"

/-- The items of a model, their fingerprints and their ledger; the one library on prov.lean. -/
@[default_target]
lean_lib «Review» where
  roots := #[`PropertyKindCalculusReview]
  globs := #[.andSubmodules `PropertyKindCalculusReview]

/-- The probes of `Review`: a two-slot contract through the three statuses, and the harvest. -/
@[default_target]
lean_lib «ReviewTests» where
  srcDir := "tests"
  roots := #[`PropertyKindCalculusReviewTests]
