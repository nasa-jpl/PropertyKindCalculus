#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/..:$PWD:$PWD/out:$LEAN_PATH"
export AUDIT_SEED=82ddf9b0ab7b7078a3ae38bb61a90cf0f03f5120
export PYTHONHASHSEED=0
mkdir -p out
python3 case48.py ../..
python3 revisions.py ../..
python3 packed.py ../..
lean -R .. -o Selective.olean Selective.lean
lean -R .. -o Revision.olean Revision.lean
cd out
lean -o Packed.olean Packed.lean
printf 'Stage.%s\n' reuse_sound same_reads_wrong_result joint_least >>packed.txt
leanexport Packed naif.Revision -- $(cat packed.txt) >supplement.ndjson
mkdir -p verify
cd verify
cp ../supplement.ndjson proof.ndjson
python3 ../../check_export.py ../packed.txt
echo "PASS. Packed replay, revision theorems and negative control."
