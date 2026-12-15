import PropertyKindCalculusReview
import PropertyKindCalculus
-- every module of `dimension/` and `iso80000/`: a module not imported here is not in the summary
import PropertyKindCalculus.AggregationLaws
import PropertyKindCalculus.AngleReform
import PropertyKindCalculus.BoundsReal
import PropertyKindCalculus.CompositeReal
import PropertyKindCalculus.Dimension
import PropertyKindCalculus.DimensionalCoverage
import PropertyKindCalculus.DimensionalHomogeneity
import PropertyKindCalculus.ExaminationCoverage
import PropertyKindCalculus.FrameReal
import PropertyKindCalculus.Function
import PropertyKindCalculus.Interaction
import PropertyKindCalculus.IsqBase
import PropertyKindCalculus.KindPrincipleFree
import PropertyKindCalculus.Observable
import PropertyKindCalculus.QuantityReal
import PropertyKindCalculus.ScaleSpanning
import PropertyKindCalculus.UnitConversion
import PropertyKindCalculus.UnitReal
import PropertyKindCalculus.Iso80000
import PropertyKindCalculus.Iso80000.Catalogue
import PropertyKindCalculus.Iso80000.IsqLift
import PropertyKindCalculus.Iso80000.Part1
import PropertyKindCalculus.Iso80000.Part1.Rounding
import PropertyKindCalculus.Iso80000.Part10
import PropertyKindCalculus.Iso80000.Part10.DefiningRelations
import PropertyKindCalculus.Iso80000.Part11
import PropertyKindCalculus.Iso80000.Part12
import PropertyKindCalculus.Iso80000.Part12.DefiningRelations
import PropertyKindCalculus.Iso80000.Part13
import PropertyKindCalculus.Iso80000.Part13.DefiningRelations
import PropertyKindCalculus.Iso80000.Part2
import PropertyKindCalculus.Iso80000.Part3
import PropertyKindCalculus.Iso80000.Part3.AreaClassification
import PropertyKindCalculus.Iso80000.Part3.AreaElement
import PropertyKindCalculus.Iso80000.Part3.DefiningRelations
import PropertyKindCalculus.Iso80000.Part3.VolumeElement
import PropertyKindCalculus.Iso80000.Part4
import PropertyKindCalculus.Iso80000.Part4.DefiningRelations
import PropertyKindCalculus.Iso80000.Part5
import PropertyKindCalculus.Iso80000.Part5.DefiningRelations
import PropertyKindCalculus.Iso80000.Part6
import PropertyKindCalculus.Iso80000.Part6.DefiningRelations
import PropertyKindCalculus.Iso80000.Part7
import PropertyKindCalculus.Iso80000.Part7.DefiningRelations
import PropertyKindCalculus.Iso80000.Part8
import PropertyKindCalculus.Iso80000.Part8.DefiningRelations
import PropertyKindCalculus.Iso80000.Part9
import PropertyKindCalculus.Iso80000.Part9.DefiningRelations
import PropertyKindCalculus.Iso80000.PlatformSizing
import PropertyKindCalculus.Iso80000.References
open Lean PropertyKindCalculus.Review

/-! The peer-review summary of this repository against `reviews/**/*.provn`; usage in `REVIEW.md`.
Run from the root: `lake -d review env lean scripts/review-status.lean`, after `lake build Dimension Iso80000`
and `lake -d review build`. -/

def config : Harvest.Config :=
  { base := "https://github.com/nasa-jpl/PropertyKindCalculus/review/"
    repository := ⟨"https://github.com/nasa-jpl/PropertyKindCalculus"⟩
    pathOf := Harvest.sourceUnder [".", "dimension", "iso80000"] }

/-- The ledger files under `dir`, in a stable order. -/
partial def ledgersUnder (dir : System.FilePath) : IO (List System.FilePath) := do
  unless ← dir.isDir do return []
  let mut out := []
  for entry in (← dir.readDir).qsort (fun a b => a.fileName < b.fileName) do
    if ← entry.path.isDir then out := out ++ (← ledgersUnder entry.path)
    else if entry.path.extension == some "provn" then out := out ++ [entry.path]
  return out

run_meta do
  let (items, warnings) ← Harvest.items config #[`PropertyKindCalculus]
  for w in warnings do IO.eprintln s!"skipped: {w}"
  let texts ← (← ledgersUnder "reviews").mapM fun f => IO.FS.readFile f
  let ledger ← match statementsOfAll texts with
    | .ok ss => pure ss
    | .error e => throwError "the ledgers under reviews/ cannot be read: {e}"
  let broken := Prov.Review.violations ledger
  unless broken.isEmpty do throwError "the ledgers under reviews/ break the vocabulary: {broken}"
  let rows := summary ledger items
  match ← IO.getEnv "REVIEW_TABLE" with
  | some "pending" => IO.print (table (pending rows))
  | some _ => IO.print (table rows)
  | none => pure ()
  for c in [Category.slot, .kind, .specialization, .edge] do
    IO.println s!"{c}: {counts (rows.filter (·.item.category == c))}"
  IO.println s!"all: {counts rows}"
