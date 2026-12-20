"""Post-holdout bounded separation, leaving original scores untouched."""
import ground as g
import json
from pathlib import Path
cases=json.loads(Path('out/revisions.json').read_text())['results']
tests=[]
for r in cases:
    # independent complete extension
    i=g.ids.index(r['id'])
    h=g.ground(r)
    tests.append((i,h,r))
g.body=b''.join(map(g.line,g.cnf))
proof=[]; vals=[]; checks=[]
for i,h,r in tests:
    a=g.gates[i]
    ok=None
    for others in (True,False):
        for x,y in [(a,h),(h,a)]:
            v=g.solve(tuple((b,) for j,b in enumerate(g.gates) if others and j!=i)+((x,),(-y,)))
            if v is not None:
                m=g.database(v)
                old=g.rules[i]['check'](m)[0]
                new=g.compile_rule(r['text'])[0](m)[0]
                assert old!=new
                assert others
                vals.append(v); checks.append((i,h,old,new))
                ok=dict(before=old,after=new,others=others,model={k:sorted(list(x),key=repr) for k,x in m.items()})
                break
        if ok:break
    print(i+1,r['id'],(ok['before'],ok['after'],ok['others']) if ok else None)
    proof.append(dict(rule=i+1,id=r['id'],changed=r['text'],witness=ok))
Path('out/diagnostic.json').write_text(json.dumps(proof,sort_keys=True,indent=1))
assert len(tests)==76 and len(vals)==75 and [r['rule'] for r in proof if r['witness'] is None]==[11]
from ground import atoms, gates, circuit, lru_cache, ids
bits={1:(1<<75)-1}
for a in atoms.values():bits[a]=sum(1<<j for j,v in enumerate(vals) if a in v)
mask=bits[1]
out=Path('out')
src=['import Std','noncomputable section','namespace Diagnosis','set_option maxRecDepth 16384',f'def full : Nat := {mask}']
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
roots=[]
def check(n,s,target):
    src.append(f'theorem {n} : {s} = {target} := by decide +kernel')
    roots.append('Diagnosis.'+n)
# First prove that every other original requirement is true in each witness.
for i,gate in enumerate(gates):
    expected=sum(1<<j for j,(k,h,old,new) in enumerate(checks) if i!=k or old)
    src.append('-- '+ids[i])
    check('original'+str(i+1),emit(gate),expected)
for j,(i,h,old,new) in enumerate(checks):
    src.append('-- '+ids[i])
    check('edited'+str(j),expr(emit(h),'&&&',str(1<<j)),(1<<j) if new else 0)
# Over arbitrary carriers and relation, closure is invariant under a swap.
src.append("""
theorem reversal {M A : Type} (rot : M → Prop) (product : M → A → A → Prop) :
    (∀ m a b, product m a b → rot m) ↔ (∀ m a b, product m b a → rot m) :=
  ⟨fun h m a b => h m b a, fun h m a b => h m b a⟩
end Diagnosis
""")
roots.append('Diagnosis.reversal')
(out/'Diagnosis.lean').write_text('\n'.join(src)+'\n')
(out/'diagnosis.txt').write_text('\n'.join(roots)+'\n')
