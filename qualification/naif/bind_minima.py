"""Check minima against all grounded outputs. No Python list of passing actions is used."""
from pathlib import Path
import json, re
out = Path("out")
tests = json.loads((out/"trials.json").read_text())["tests"]
rows = re.findall(r'^theorem row(\d+) : (\w+) = (\d+) := by decide \+kernel$',(out/"Packed.lean").read_text(),re.M)
assert [int(k) for k,_,_ in rows]==list(range(1,49))
expr = ', '.join(e for _,e,_ in rows)
# This numeral is only a reduction hint. Lean proves equality from the circuit itself.
combined = (1<<1440)-1
for _,_,n in rows: combined &= int(n)
src="""import Packed
import naif.Selective
noncomputable section
open Packed Stage
namespace Verified
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
def weight (s : List Nat) := s.foldl (fun n i => n + 2^i) 0
def intersect : List Nat → Nat
  | [] => 2^1440 - 1
  | x::xs => x &&& intersect xs
theorem covers (xs : List Nat) (j : Nat) :
    (intersect xs).testBit j = true ↔ j < 1440 ∧ ∀ x ∈ xs, Nat.testBit x j = true := by
  induction xs with
  | nil => rw [intersect, Nat.testBit_two_pow_sub_one]; simp
  | cons x xs ih =>
    simp only [intersect, Nat.testBit_and, Bool.and_eq_true_iff, ih, List.forall_mem_cons]
    exact ⟨fun ⟨p,q,r⟩ => ⟨q,p,r⟩, fun ⟨p,q,r⟩ => ⟨q,p,r⟩⟩
def test (offset width mask : Nat) (undo : List Nat) : Bool :=
  decide (weight undo < width) && Nat.testBit mask (offset + weight undo)
theorem test_iff (xs : List Nat) (offset width : Nat) (undo : List Nat) :
    test offset width (intersect xs) undo = true ↔
    weight undo < width ∧ offset + weight undo < 1440 ∧
      ∀ x ∈ xs, Nat.testBit x (offset + weight undo) = true := by
  simp only [test, Bool.and_eq_true_iff, decide_eq_true_eq, covers]
"""
src+=f"""
def outputs : List Nat := [{expr}]
theorem size : outputs.length = 48 := by rfl
def certificate : Nat := {combined}
theorem compiled : intersect outputs = certificate := by decide +kernel
"""
roots=['Verified.covers','Verified.test_iff','Verified.size','Verified.compiled']
offset=0
for i,t in enumerate(tests):
    actions=list(range(len(t['delta'])))
    answer=t['restore']
    width=2**len(actions)
    assert len(set(answer))==len(answer) and set(answer)<=set(actions)
    path=''.join('Choice.take (' if j in answer else 'Choice.skip (' for j in actions)+'Choice.done _'+')'*len(actions)
    src+=f"""theorem minimum{i} : optimal (test {offset} {width} (intersect outputs)) {actions} {answer} := by
  rw [compiled]
  exact minimum _ _ _ ({path}) (by decide +kernel) (by decide +kernel)
"""
    roots.append(f'Verified.minimum{i}')
    offset+=width
assert offset==1440 and len(tests)==96
(out/"Bound.lean").write_text(src+"end Verified\n")
(out/"bound.txt").write_text('\n'.join(roots)+'\n')
