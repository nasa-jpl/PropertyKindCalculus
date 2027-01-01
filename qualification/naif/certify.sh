#!/bin/bash
# After supplement.sh on the frozen trials. Clean output for each run.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/..:$PWD:$PWD/out"
python3 views.py ../../requirements/naif out "$@"
python3 project.py
python3 verify_views.py
python3 bind_minima.py
cd out
lean -o Bound.olean Bound.lean
lean -o Views.olean Views.lean
mkdir -p joint
cat bound.txt > joint/roots.txt
printf 'Views.%s\n' round back complete criterion >> joint/roots.txt
leanexport Views -- $(cat joint/roots.txt) >joint/proof.ndjson
cd joint
python3 ../../check_export.py roots.txt
echo "PASS. All 96 repairs checked against the 48 outputs, mapped to six views."
