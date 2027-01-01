#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 diagnose.py ../..
cd out
export LEAN_PATH="$PWD"
lean -o Diagnosis.olean Diagnosis.lean
mkdir -p diagnosis
leanexport Diagnosis -- $(cat diagnosis.txt) > diagnosis/proof.ndjson
cd diagnosis
python3 ../../check_export.py ../diagnosis.txt
echo PASS
