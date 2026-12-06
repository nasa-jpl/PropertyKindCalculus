/-
# The registry of intended API that nothing in the built package reaches

One `#api_surface decl "reason"` line (`PropertyKindCalculus/ApiSurface.lean`) per declaration
that the unused-declaration audit (`lake exe unused-audit`, `TOOLS.md` §7) would report and that
is kept on purpose. The audit takes every entry as a root. A renamed or deleted entry stops this
module compiling, so the intent recorded here cannot dangle.

Before adding a line, try to state the declaration's law instead (a round trip, an agreement, a
homomorphism): a theorem is the stronger record, and `PropertyKindCalculus/ApiLaws.lean` is where
the first ones went. A line here says why the declaration is kept *without* one. The audit reports
the entries a law has since made redundant, and those lines are then deleted.
-/

module

public import PropertyKindCalculus.ApiSurface
public meta import PropertyKindCalculus.ApiSurface
public import PropertyKindCalculus.Foundations
public import PropertyKindCalculus.DocGenMath.Term
public import PropertyKindCalculus.Index.Markdown
public import PropertyKindCalculus.Interchange.Harvest
public import PropertyKindCalculus.Review.Ledger
public import PropertyKindCalculus.Uncertainty.BudgetDag
public import PropertyKindCalculus.Uncertainty.Conformity

namespace PropertyKindCalculus

/-! ## Called by a script that `lean --run` executes and Lake does not build -/

#api_surface Index.indexJson
  "entry point of scripts/emit-index-json.lean, which Lake does not build and so leaves no reference"
#api_surface Interchange.Harvest.harvestKindCatalogue
  "entry point of scripts/emit-sbvr-kinds.lean (the SBVR kinds check of CI), which Lake does not build"
#api_surface Review.statementsOfAll
  "entry point of scripts/review-status.lean (the review status of CI), which Lake does not build"

/-! ## Conversions and constructors of semantic types whose law is not stated yet -/

#api_surface Designated.prod
  "the designation of a joint object, the pair counterpart of `Designated.ofInjective`; it carries \
   its own injectivity proof, and no exhibit instantiates it yet"
#api_surface DocGenMath.MathSystem.ofTerm
  "the embedding of a term as a system with no auxiliary equation; the law that rendering it \
   agrees with rendering the term is not stated yet"
#api_surface Uncertainty.UncertainQuantity.toEstimateQ
  "the reading of an uncertain quantity down to its leaf estimate, the counterpart of \
   `EstimateQ.ofInputDist`; their agreement on a value at the mean is not stated yet"
#api_surface Uncertainty.Conformity.Tolerance.ofIcc
  "the two-sided tolerance of a kind-indexed interval, with `atMost` and `atLeast` the three ways \
   to state a tolerance; the law that it keeps both endpoints is not stated yet"
#api_surface Uncertainty.Conformity.Tolerance.atLeast
  "the one-sided lower tolerance limit, the dual of `Tolerance.atMost`, which the examples use"

end PropertyKindCalculus
