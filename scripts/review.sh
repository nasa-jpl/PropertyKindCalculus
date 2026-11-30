#!/usr/bin/env bash
# Peer review of the repository's modules (reviews/README.md): builds tools/review/, the Lake package
# that requires prov.lean (Lake fetches it with the ambient git credentials), then runs one of its
# two commands from the root:
#
#   scripts/review.sh prov-review check|status|verify|install-hook ...   prov.lean's own command
#   scripts/review.sh pkc-review fingerprint|status|record|self-test ...  fingerprints, report, records
#   scripts/review.sh check                       prov-review check on every ledger under reviews/
#
# `pkc-review` runs under `lake env`, so that --items and --declaration find the root package's build.
set -euo pipefail
cd "$(dirname "$0")/.."
( cd tools/review && lake build pkc-review prov/prov-review >&2 )
bin=tools/review/.lake/build/bin
prov=tools/review/.lake/packages/prov/.lake/build/bin
case "${1:-}" in
  prov-review) shift; exec "$prov/prov-review" "$@" ;;
  pkc-review) shift; exec lake env "$bin/pkc-review" "$@" ;;
  check)
    mapfile -d '' ledgers < <(find reviews -name '*.provn' -print0 | sort -z)
    if [ "${#ledgers[@]}" -eq 0 ]; then echo "no ledger under reviews/ yet"; exit 0; fi
    exec "$prov/prov-review" check "${ledgers[@]}" ;;
  *) sed -n '2,10p' "$0" >&2; exit 64 ;;
esac
