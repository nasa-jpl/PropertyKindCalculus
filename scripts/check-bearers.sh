#!/usr/bin/env bash
# The bearer acceptance test from its source: convert sysml/examples/ObservatoryBearers.sysml
# with OpenSysML, read it, have the kernel check the generated module, and compare what was
# read and reported with the copies the `Tests` suite checks without OpenSysML
# (tests/fixtures/bearers/). `--update` rewrites those copies and the committed generated
# module instead of comparing.
#
# Needs OpenSysML's `sysml` on PATH (or SYSML=/path/to/sysml) and `lake build Interchange`.
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/ingest-sysml.sh sysml/examples/ObservatoryBearers.sysml
gen=.lake/build/sysml/Generated
fix=tests/fixtures/bearers
if [ "${1:-}" = "--update" ]; then
  cp "$gen/ObservatoryBearers.pkc.json" "$gen/ObservatoryBearers.bearers.txt" "$fix/"
  PKC_EMIT_FROM="$fix/ObservatoryBearers.pkc.json" \
    PKC_EMIT_MODULE=PropertyKindCalculus.Tests.Interchange.ObservatoryBearers \
    PKC_EMIT_OUT=tests/PropertyKindCalculus/Tests/Interchange/ObservatoryBearers.lean \
    lake env lean scripts/emit-lean-from-model.lean
  echo "check-bearers: fixtures updated"
  exit 0
fi
diff -u "$fix/ObservatoryBearers.pkc.json" "$gen/ObservatoryBearers.pkc.json"
diff -u "$fix/ObservatoryBearers.bearers.txt" "$gen/ObservatoryBearers.bearers.txt"
echo "check-bearers: the model read from SysML and its verdicts are the committed ones"
