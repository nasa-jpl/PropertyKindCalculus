import Lake
open Lake DSL

/-!
# `pkc-review` — peer review of this repository's modules, on prov.lean (`reviews/README.md`)

A Lake package of its own, so that the root package and whoever requires it never resolve the
`require` of the private prov.lean; `scripts/review.sh` builds it where the credentials are. It
gives `prov-review`, prov.lean's own command, and `pkc-review`, which computes the fingerprints
prov.lean compares and reports the status of every module and of the four-category items.
-/

package «pkc-review-tools» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩]
  requiresModuleSystem := true

-- prov.lean v0.3.0, the release whose `provr:` vocabulary and `prov-review` the ledgers follow.
require prov from git
  "https://github.com/Open-MBEE/prov.lean" @ "69365d380ba246431c2f5e344c0c6aeca0821d5c"

lean_lib PkcReview where
  globs := #[.submodules `PkcReview]

/-- `pkc-review fingerprint|status|record|self-test`; `scripts/review.sh` runs it from the root. -/
@[default_target]
lean_exe «pkc-review» where
  root := `PkcReviewCli
  supportInterpreter := true  -- `--items` imports the root package in process (`importModules`)
