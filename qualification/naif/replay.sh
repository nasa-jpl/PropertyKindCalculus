#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/..:$PWD:$PWD/out:$LEAN_PATH"
export PYTHONHASHSEED=0
mkdir -p out
python3 controls.py ../..
lean -R .. -o Selective.olean Selective.lean
cd out
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Contracts Control Impact Repairs; do
  lean -o "$m.olean" "$m.lean"
done
printf 'Stage.%s\n' transport least repaired detected minimum opposite_Y false_reversal > roots.txt
for i in {1..48}; do
  echo Stage.impact$i >> roots.txt
  if [[ "$i" != 29 ]]; then echo Stage.rule$i >> roots.txt; fi
done
for i in {0..95}; do echo Stage.repair$i >> roots.txt; done
leanexport naif.Selective Impact Contracts Control Repairs -- $(cat roots.txt) >proof.ndjson
python3 ../check_export.py roots.txt
echo "PASS. All expected roots checked and corrupted export refused."
