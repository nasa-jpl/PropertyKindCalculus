# Instructions for agents working in this repository

## Never propose deleting a declaration for lack of callers

A conversion to or from a semantic type, an inverse, an instance, or the denotation of a data
field (a reader, a renderer, a lookup) is never proposed for deletion because nothing calls it.
Such a declaration is part of what its type means. What it lacks is its law, not a caller.

When looking for unused code:

1. Do not search the sources for callers (`grep`, `rg`, an editor's "find references"). Build
   every target and the blueprint, then run the Lean audit: `lake exe unused-audit`
   (`TOOLS.md` §7). It computes reachability over the built environment from the theorems, the
   instances, the registry, the published items, the consumers and the blueprint.
2. For each declaration the audit reports, do exactly one of:
   - **state its law**: a theorem that uses it (a round trip, an agreement between two readers
     or printers, a homomorphism), beside the declaration or in
     `PropertyKindCalculus/ApiLaws.lean`;
   - **register it**: `#api_surface decl "reason"` in `apiregistry/`, with a reason that says
     why it is kept without a law. Never register in bulk, and never with a reason that only
     restates the name;
   - **raise it for a human decision**: list it in the pull request description and leave the
     code as it is.
3. Deleting a reported declaration needs that human decision first. A line in
   `tools/unused-audit.baseline` is a declaration nobody has triaged yet; it is not an approval
   to delete.
4. `lake exe unused-audit --gate` runs in CI. A new finding fails it; so does a baseline line
   that is no longer a finding (delete the line). Never add a line to the baseline, by hand or
   with `--write-baseline`: on a pull request CI compares it with the target branch's and fails
   on a line the target lacks.

## Examples and tests enter numbers only as named quantities

An example or a test in this repository enters a number only as a measured input: a named
quantity of a root kind, declared with its type. Everything else is built from those
quantities with the public operations. The human-facing statement, with the reason, is in
[`CONTRIBUTING.md`](CONTRIBUTING.md).

1. No bare number as an argument, and no number that stands for a quantity without its kind.
   Declare `def metre : Quantity radialDistance ℝ := ⟨1⟩`, say in which unit the magnitudes
   are, and pass `metre`.
2. No value computed by hand. A derived value is a theorem about a term built with the public
   API (`(wireLevel reMetre metre tenMetres).magnitude = Real.log 10`), never a literal with a
   comment.
3. Levels are the worked case:
   - a level is built with `LevelKind.ofRoot` from a reference and a quantity of the root kind;
   - a change of reference is the new reference read as a level re the old one
     (`LevelKind.ofRoot_shift`), not a number;
   - a tolerance is a typed gain (`Quantity lk.gainKind R`). A gain has no reference, so it
     may be entered as a typed quantity;
   - interval membership is a named predicate (`IccQ.Mem`), not two inline inequalities.
4. Where a file does not follow the rule (an experiment on an upstream definition that takes
   bare reals, for instance), say so in the file and in the pull request description.

5. The level-literal lint (`TOOLS.md` §8) fails the build on a quantity of a level kind built
   from a numeral (`⟨30⟩ : Quantity dBm.toKind Int`) in `examples/`, `tests/` and `ForPhysLib/`.
   - Fix a finding by building the level with `LevelKind.ofRoot`. Do not add a module to
     `awaitingDecision` in `tools/Tools/LevelLiterals.lean`, and do not use
     `set_option pkc.levelLiteral.allow` unless a maintainer agreed to the reason.
   - A clean build does not show that the rule is followed. The lint cannot check names,
     comments, units stated in doc comments, or hand-computed expected values: items 1, 2 and
     4 are still yours to check.

`ForPhysLib/Electromagnetism/Current/InfiniteWire/` follows the rule and is the model.
