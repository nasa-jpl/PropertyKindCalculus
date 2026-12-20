"""Reconstruct a second finite semantics directly from the grammar and replay 69,120 cells in Lean."""
from ground import *
from collections import Counter
out=Path('out')
trials=json.loads((out/'trials.json').read_text())['tests']
activate=tuple(tuple(a for (k,_),a in atoms.items() if k==rel) for rel in ("statesMatrix","statesQuaternion","statesEulerAngle"))
baseline=solve(tuple((g,) for g in gates)+activate)
receipts=[]
for record in trials:
    diffs=[atoms[key,tuple(row)] for key,row in record['delta']]
    for m,failed in enumerate(record['failures']):
        changed={a for i,a in enumerate(diffs) if not m&(1<<i)}
        receipts.append((baseline^changed,set(failed)))
assert len(receipts)==1440
mask=(1<<len(receipts))-1
bits={1:mask}
for a in atoms.values():bits[a]=sum(1<<j for j,(s,_) in enumerate(receipts) if a in s)
src=['import Std','noncomputable section','namespace Packed','set_option maxRecDepth 16384',f'def full : Nat := {mask}']
cache={}
def expr(a,op,b):
    k=a,op,b
    if k not in cache:
        tag='g'+str(len(cache))
        cache[k]=tag
        src.append(f'def {tag} : Nat := {a} {op} {b}')
    return cache[k]
def combine(xs):
    if len(xs)==1:return xs[0]
    n=len(xs)//2
    return expr(combine(xs[:n]),'&&&',combine(xs[n:]))
@lru_cache(None)
def emit(a):
    if a<0:return expr('full','^^^',emit(-a))
    if a in bits:return str(bits[a])
    return combine(list(map(emit,circuit[a])))
for i,g in enumerate(gates,1):
    name=emit(g)
    target=sum(1<<j for j,(_,bad) in enumerate(receipts) if i not in bad)
    src.append('-- '+ids[i-1])
    src.append(f'theorem row{i} : {name} = {target} := by decide +kernel')
src.append('end Packed')
(out/'Packed.lean').write_text('\n'.join(src)+'\n')
(out/'packed.txt').write_text('\n'.join('Packed.row'+str(i) for i in range(1,49))+'\n')
print(len(receipts),len(gates),len(cache),flush=True)
