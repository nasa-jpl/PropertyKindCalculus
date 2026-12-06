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
