import PropertyKindCalculus.Interchange

open Lean PropertyKindCalculus.Interchange

/-! `PkcModel` JSON → the Lean module `EmitLean.emit` writes for it, under a given module
name: `PKC_EMIT_FROM` names the `.pkc.json`, `PKC_EMIT_MODULE` the module, `PKC_EMIT_OUT` the
file. `scripts/check-bearers.sh --update` uses it for the generated module the `Tests` suite
carries. -/

run_meta do
  let some src ← IO.getEnv "PKC_EMIT_FROM" | throwError "PKC_EMIT_FROM is not set"
  let some module ← IO.getEnv "PKC_EMIT_MODULE" | throwError "PKC_EMIT_MODULE is not set"
  let some out ← IO.getEnv "PKC_EMIT_OUT" | throwError "PKC_EMIT_OUT is not set"
  match PkcModel.ofJsonString (← IO.FS.readFile src) with
  | .ok m => IO.FS.writeFile out (EmitLean.emit m module)
  | .error e => throwError "{src}: {e}"
