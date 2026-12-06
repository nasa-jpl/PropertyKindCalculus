/-
# `#api_surface decl "reason"` — the intended API that has no caller yet

A reachability scan answers "who uses this declaration?", and for part of an algebraic API the
honest answer is "nobody yet": a conversion to or from a semantic type, an inverse, the denotation
of a data field. Such a declaration is not dead code. It is the meaning of a data type, and what
it lacks is its *law* (a round trip, an agreement between two readers, a homomorphism), not a
caller. A scan that reads "no caller" as "delete" removes the very thing the law would be about.

The first remedy is to state the law: a theorem is a kernel-checked user, and the unused-declaration
audit (`lake exe unused-audit`, `TOOLS.md` §7) takes every theorem as a root. This command is the
second remedy, for the declaration whose law is not stated yet or that is kept for another reason:

    #api_surface PropertyKindCalculus.Foo.toBar "inverse of `Foo.ofBar`; round trip not yet proved"

It records the declaration, with the reason, in an environment extension the audit reads as a root.
The name is resolved when the command elaborates, so the registry module stops compiling the day a
registered declaration is renamed or deleted: the build fails where the intent was written down.
The reason is mandatory and not blank, as for `@[kindPrincipleFree]` and `@[kindRequirementFree]`:
an entry without one would be a way to silence the audit.

Entries live in the registry modules (`apiregistry/`), not beside the declaration: a line beside
the declaration is deleted with it, and nothing would then fail.
-/

module

public import Lean

-- The extension serves the command below and the audit executable, so the phase check is relaxed
-- for this file (the module system's mixed-use escape, as in `KindRequirement.lean`).
set_option compiler.relaxedMetaCheck true

public section Interface

namespace PropertyKindCalculus

open Lean

/-- One registered declaration of the intended API surface, with why it is kept. -/
structure ApiSurfaceEntry where
  /-- The registered declaration (resolved, so it cannot dangle). -/
  decl : Name
  /-- Why the declaration is intended API although nothing calls it. Required and not blank. -/
  reason : String
  /-- The registry module the entry was written in. -/
  module : Name
  deriving Repr, Inhabited, BEq

/-- Environment extension collecting every `#api_surface` entry, local and imported. Two modules
that do not import each other can each hold an entry for one declaration: importing cannot fail,
so `lake exe unused-audit`, which imports every registry module, refuses the pair. -/
initialize apiSurfaceExt :
    SimplePersistentEnvExtension ApiSurfaceEntry (Array ApiSurfaceEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun a e => a.push e
    addImportedFn := fun ess => ess.foldl (init := #[]) (· ++ ·)
  }

/-- Every registered entry in the environment, in registration order. -/
def apiSurfaceEntries (env : Environment) : Array ApiSurfaceEntry :=
  apiSurfaceExt.getState env

open Elab Command in
/-- `#api_surface decl "reason"` registers `decl` as intended API. It fails when `decl` does not
resolve to exactly one declaration, when the reason is blank, or when `decl` is registered twice. -/
elab "#api_surface " d:ident reason:str : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let r := reason.getString
  if r.all Char.isWhitespace then
    throwErrorAt reason "`#api_surface` on '{decl}' needs a reason: an entry without one \
      silences the unused-declaration audit instead of recording an intent"
  let env ← getEnv
  if let some e := (apiSurfaceEntries env).find? (·.decl == decl) then
    throwErrorAt d "'{decl}' is already registered as API surface in {e.module}: {e.reason}"
  modifyEnv fun env => apiSurfaceExt.addEntry env { decl, reason := r, module := env.mainModule }

end PropertyKindCalculus

end Interface
