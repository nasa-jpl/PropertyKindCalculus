#!/usr/bin/env bash
# CI: the review ledgers of the checkout in HEAD_DIR follow the `provr:` vocabulary, and every
# commit of RANGE that changes one is signed by a listed reviewer (reviews/README.md):
#
#   scripts/review-ci.sh HEAD_DIR [RANGE]
#
# HEAD_DIR is a full-history checkout of the commit under review: the pull request's head, not the
# merge commit GitHub generates. The tools are built here, in tools/review/.
set -euo pipefail
cd "$(dirname "$0")/.."
( cd tools/review && lake build pkc-review prov/prov-review >&2 )
prov="$PWD/tools/review/.lake/packages/prov/.lake/build/bin/prov-review"
tools/review/.lake/build/bin/pkc-review self-test
cd "$1"
mapfile -d '' ledgers < <(find reviews -name '*.provn' -print0 | sort -z)
if [ "${#ledgers[@]}" -eq 0 ]; then
  echo "no ledger under reviews/ yet"
else
  "$prov" check "${ledgers[@]}"
fi
if [ -n "${2:-}" ]; then
  "$prov" verify "$2"
fi
