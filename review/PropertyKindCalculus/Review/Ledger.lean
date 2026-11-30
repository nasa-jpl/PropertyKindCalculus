/-
# Ledger files

A review ledger is a PROV-N document `prov-review` checks (`REVIEW.md`). `statementsOf` reads one
and `record` adds a review to one, so a reviewer writes a record in Lean and never PROV-N by hand.
-/

module

public import PropertyKindCalculus.Review.Item
public import Prov.Review.Ledger
public import Prov.N.Parse
public import Prov.N.Print

@[expose] public section Blanket

namespace PropertyKindCalculus.Review

open Prov.DM (Statement)

/-- The namespace declarations of a new ledger: `provr:`, `pkcr:` and the client's own prefixes. -/
def decls (prefixes : List (String × String)) : Prov.N.Decls :=
  { doc := { prefixes := ("provr", Prov.Review.provr) :: ("pkcr", methodNamespace) :: prefixes } }

/-- The statements of a ledger file; an empty file states nothing. -/
def statementsOf (text : String) : Except String (List Statement) :=
  match Prov.Review.ledgerStatements text with
  | .ok ss => .ok ss
  | .error p => .error (toString p)

/-- The statements of several ledger files together. -/
def statementsOfAll (texts : List String) : Except String (List Statement) :=
  texts.foldlM (fun acc t => do return Prov.Review.addNew acc (← statementsOf t)) []

/-- The ledger as PROV-N, refused unless it reads back as the same statements. -/
def printLedger (ds : Prov.N.Decls) (ss : List Statement) : Except String String :=
  let text := Prov.N.print ds { statements := ss }
  match Prov.N.parse text with
  | .ok p => if p.doc.statements == ss then .ok text
             else .error "the ledger does not read back as written: declare a prefix for its IRIs"
  | .error e => .error s!"the ledger does not read back as written: {e}"

/-- The ledger file `text` with the review `r` added, refused when the result breaks a `provr:`
rule. `ds` declares the prefixes of a new ledger; an existing one keeps its own. -/
def record (ds : Prov.N.Decls) (text : String) (r : Prov.Review.Review) : Except String String := do
  let (ds, old) ← if text.toList.all Prov.N.isWs then pure (ds, [])
    else match Prov.N.parse text with
      | .ok p => pure (p.decls, p.doc.statements)
      | .error e => throw e
  let ss := Prov.Review.addNew old r.statements
  match Prov.Review.violations ss with
  | [] => printLedger ds ss
  | vs => throw s!"the ledger would break: {", ".intercalate (vs.map toString)}"

end PropertyKindCalculus.Review

end Blanket
