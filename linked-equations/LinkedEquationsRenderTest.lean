import LinkedEquations
import Verso
import VersoManual

open Verso
open Verso.Genre
open Verso.Genre.Manual
open LinkedEquations

private def testResolver : Resolver :=
  { resolve := fun kind args => do
      match kind, args with
      | "kind", ["A"] => pure <| some <| .url "api/A.html#A" "A"
      | "kind", ["B"] => pure <| some <| .url "api/B.html#B" "B"
      | _, _ => pure none }

@[directive]
def equation : DirectiveExpanderOf Unit :=
  equationDirective testResolver

@[role]
def m : RoleExpanderOf Unit :=
  inlineMathRole

#docs (Verso.Genre.Manual) oneOfKindTest "Resolver-backed kind targets in oneOf" :=
:::::::
# Kind target alternatives
%%%
tag := "one-of-kind-test"
%%%
:::equation
```
x = 1
```
```
x = oneOf kind A | kind B
```
:::
:::::::

def main : IO Unit :=
  pure ()
