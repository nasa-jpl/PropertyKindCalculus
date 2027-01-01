"""Connect the serialized review views to the actual rows used for the Lean lower bounds."""
from pathlib import Path
import csv
from views import read, require
out=Path('out')
view=out/'views'
def index():
    ledger=list(csv.DictReader((out/'links.csv').open()))
    entries=list(csv.DictReader((view/'index.csv').open()))
    require(len(ledger)==len(entries)==48,'index size')
    flips=[]
    for b in range(6):
        path=view/f'case-{b+1}'
        g=read(path/'ac_graph.yaml')
        nodes={n['id']:n for n in g['nodes']}
        edges=[e for e in g['edges'] if e['target']=='STRATEGY-004' and not e['is_attack']]
        slots=[f'REQUIREMENT-{i:03}' for i in range(1,9)]
        require(len(nodes)==len(g['nodes'])==len(g['edges'])==29,'case size')
        require(sorted(e['source'] for e in edges)==slots,'wrong support edges')
        bindings=read(path/'ac_sbvr.yaml')['bindings']
        sentences=read(path/'sbvr/statements.yaml')
        require(set(bindings)==set(slots)|{'__case__'} and len(sentences)==8,'unexpected binding')
        for s,slot in enumerate(slots):
            record=entries[b*8+s]
            i=int(record['Lean index'])-1
            require(0<=i<48,'invalid Lean index')
            rid=record['rule']
            require(record['view']==path.name and record['local slot']==slot and
                    record['global node']==ledger[i]['FACE'] and ledger[i]['id']==rid and
                    ledger[i]['Lean']==f'Stage.rule{i+1}','wrong row')
            require(bindings[slot]==dict(file='sbvr/statements.yaml',identifier=rid) and
                    nodes[slot]['title']==sentences[rid] and nodes[slot]['kind']=='REQUIREMENT',
                    'wrong node or content')
            flips.append(i)
    require(sorted(flips)==list(range(48)),'coverage')
    return flips

def emit(flat):
    inverse=[divmod(flat.index(i),8) for i in range(48)]
    src="""import Bound
open Verified
noncomputable section
namespace Views
def row (b : Fin 6) (s : Fin 8) : Fin 48 :=
  (#["""+','.join('#['+','.join(str(v) for v in flat[i:i+8])+']' for i in range(0,48,8))+"""] : Vector (Vector (Fin 48) 8) 6)[b][s]
def slot (i : Fin 48) : Fin 6 × Fin 8 :=
  (#["""+','.join(f'({b},{s})' for b,s in inverse)+"""] : Vector (Fin 6 × Fin 8) 48)[i]
theorem round (i : Fin 48) : row (slot i).1 (slot i).2 = i := by
  revert i; decide +kernel
theorem back (b : Fin 6) (s : Fin 8) : slot (row b s) = (b,s) := by
  revert b s; decide +kernel
theorem complete (P : Fin 48 → Prop) :
    (∀ i, P i) ↔ ∀ b s, P (row b s) :=
  ⟨fun h b s => h (row b s), fun h i => (round i) ▸ h (slot i).1 (slot i).2⟩
def output (i : Fin 48) := outputs.get (Fin.cast size.symm i)
theorem criterion (offset width : Nat) (undo : List Nat) :
    test offset width (intersect outputs) undo = true ↔
    weight undo < width ∧ offset + weight undo < 1440 ∧
    ∀ b s, Nat.testBit (output (row b s)) (offset + weight undo) = true := by
  rw [test_iff, ← complete (fun i => Nat.testBit (output i) (offset + weight undo) = true)]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h i => h _ (List.get_mem _ _)
  · intro h x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact h (Fin.cast size i)
end Views
"""
    return src.replace('(#[' ,'(#v[').replace(',#[',',#v[').replace('[#[','[#v[')
if __name__=='__main__':
    (out/'Views.lean').write_text(emit(index()))
