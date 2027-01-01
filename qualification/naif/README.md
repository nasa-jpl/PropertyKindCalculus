# Which NAIF evidence survives a change?

A matrix product can keep its identifier, wording and set of relations while the
arguments of the product trade places. A dependency-only cache can then reuse
a proof of the wrong statement. Start with `Stage.same_reads_wrong_result` in
[Revision.lean](Revision.lean) and the ordered product in [controls.py](controls.py).

From the repository root on this branch, run `lake build NaifQualification`.
This builds both Lean modules without either outstanding case-study PR.

* `Stage.reuse_sound` requires the same logical payload under a fixed interpreter
  and an unchanged interpretation of every relation the query reads.
* `Stage.joint_least` gives the least formula and relation restorations for that
  policy across any requested set of statements. A change can invalidate reuse
  even if the new statement is still true.
* `Stage.minimum` checks a different question. Does a proposed rollback pass,
  and can any smaller selection from the offered actions pass? The replay uses
  whole-relation rollbacks and requires all 48 grounded results to hold.

## Review FACE separately

Run in a checkout of this PR. Python 3.12 and PyYAML 6.0.3 were used. Fetch the
inputs once. The script checks for the pinned commits and reads only committed files.

```sh
git fetch --no-tags https://github.com/nasa-jpl/PropertyKindCalculus.git refs/pull/147/head refs/pull/148/head
bash qualification/naif/review.sh --structural-only
```

With the evaluator used for #148 (Open-MBEE/face.lean at 1418610), run this
separately. Set FACE to the absolute path of that checkout.

```sh
(cd "$FACE" && lake build face-eval)
bash qualification/naif/review.sh --face-eval "$FACE/.lake/build/bin/face-eval"
```

Each invocation prints a fresh output directory. The native path checks #148's
original eight formulations, then writes and rechecks formulations in six copies
of the 29-node case. It checks eight linked necessity statements per copy and
requires `consistent: true` from each evaluation. Inspect `views/index.csv`,
`links.csv`, and each `views/case-*/ac_sbvr.formulations.yaml` and
`evaluation.yaml`. Local slots repeat. Join on the source identifier.
The first view retains the eight original bindings. The other 40 are proposals.
Review role order, quantifiers and units against the generated Lean expressions.
Neither the structural checks nor six consistent views establish overall support.

## Reproduce the proof exports

The integration run used #147 at d23db195, #148 at 6f9bc85b and main at
e357962f. After the fetch above, assemble the inputs outside the working tree.
Use Bash with the repository's pinned toolchain, including cadical, leanexport
and nanoda_bin. Run Python with assertions enabled. The real-valued contract
uses Mathlib. The remaining 47 can be checked without building that target.

```bash
set -euo pipefail
work=$(mktemp -d)
echo "$work"
git archive d23db1953deafbd652d0365d370f1e4c353627e6 | tar -x -C "$work"
git archive 6f9bc85be4130178e18733e08465c77399d4440c requirements/naif/face | tar -x -C "$work"
git archive HEAD qualification/naif | tar -x -C "$work"
cd "$work"
export PATH="$(lean --print-prefix)/bin:$PATH"
export AUDIT_SEED=82ddf9b0ab7b7078a3ae38bb61a90cf0f03f5120
export REVISION_SEED=91bbe31ca815e0c9539b46f2c5f7de7fd87e909c
export LEAN_PATH="$PWD/.lake/build/lib/lean"
lake build +PropertyKindCalculus.FrameQuaternion
(
  cd qualification/naif
  bash replay.sh
  bash supplement.sh
  bash diagnose.sh
  bash certify.sh --structural-only
)
unset LEAN_PATH
lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Tactic.FinCases Mathlib.Tactic.LinearCombination Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith
lake build +PropertyKindCalculus.QuaternionReal
lake env lean -o qualification/naif/out/RealCase.olean qualification/naif/out/RealCase.lean
export LEAN_PATH="$PWD/qualification/naif/out:$(lake env printenv LEAN_PATH)"
cd qualification/naif/out
mkdir real
cd real
echo Stage.rule29 > roots.txt
leanexport RealCase -- Stage.rule29 > proof.ndjson
python3 ../../check_export.py roots.txt
```

The two evaluators share a restricted vocabulary reader. They compare 96
held-out relation changes across 1,440 rollback subsets. The generated Lean
proofs check 69,120 finite outcomes. The minimum certificates in `Bound.lean`
use all 48 output vectors. `Views.lean` checks the resulting index bijection.
Nanoda checks five exports and must reject an ill-typed copy of each.

Keep the first experiment separate from the 76 formula edits. The initial models
distinguished 66. A subsequent search found witnesses for 75 while retaining
the other 47 requirements in each case. The remaining reversal is equivalent
by exchange of two universal binders. See `Diagnosis.reversal` in `diagnose.py`.

The translation from English, role mapping, grounding and YAML reader remain
outside the proofs. The 26 A/C links use #147. The other 22 use B/D reference
types, with angle occurrences distinguished by slot. These checks do not certify
a production frame implementation, floating-point tolerances or arbitrary edits.
