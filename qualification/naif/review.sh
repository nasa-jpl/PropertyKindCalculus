#!/usr/bin/env bash
# Read committed sources. Keep generated files outside the package and its Lean audit.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
case "$#" in
  1) [[ "$1" == --structural-only ]] || exit 2 ;;
  2) [[ "$1" == --face-eval && "$2" == /* && -x "$2" ]] || {
       echo "Expected --face-eval /absolute/path/to/face-eval" >&2
       exit 2
     } ;;
  *) echo "Usage: bash qualification/naif/review.sh --structural-only | --face-eval /absolute/path/to/face-eval" >&2
     exit 2 ;;
esac

laws=d23db1953deafbd652d0365d370f1e4c353627e6
face=6f9bc85be4130178e18733e08465c77399d4440c
for rev in "$laws" "$face"; do
  if ! git cat-file -e "$rev^{commit}" 2>/dev/null; then
    echo "Missing pinned input $rev. Fetch #147 and #148 as in the README." >&2
    exit 1
  fi
done

work=$(mktemp -d)
echo "Review output: $work/qualification/naif/out"
git archive HEAD qualification/naif requirements/naif/domains | tar -x -C "$work"
git archive "$laws" requirements/PropertyKindCalculus/Requirements/RotationAnnotations.lean | tar -x -C "$work"
git archive "$face" requirements/naif/face | tar -x -C "$work"
cd "$work/qualification/naif"
if [[ "$1" == --face-eval ]]; then
  "$2" --formulations ../../requirements/naif/face --check
fi
python3 case48.py ../..
python3 views.py ../../requirements/naif out "$@"
python3 verify_views.py
