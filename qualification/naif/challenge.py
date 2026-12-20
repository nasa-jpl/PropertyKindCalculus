"""Held-out relational changes. Compare two evaluators and certify finite rollback minima."""
from syntax48 import *
from ground import database,solve,gates,atoms,optional
import random,os,csv
from collections import defaultdict
out=Path('out')
rng=random.Random(os.environ['AUDIT_SEED'])
sites=defaultdict(set)
for key,row in atoms:
    if not key.startswith('is:') and all(v!='icrf' and v!=0 for v in row if key in ('hasFrameDefinition','convertsVectors','(fixed-offset-frame)(isOffsetFrom)(relative-frame)','(engineering-quaternion)(isEquivalentTo)(spice-quaternion)')):
        sites[key].add(row)
# The old solver supplies a satisfying reference. It does not choose repairs.
activate=tuple(tuple(a for (k,_),a in atoms.items() if k==rel) for rel in ("statesMatrix","statesQuaternion","statesEulerAngle"))
baseDB=database(solve(tuple((g,) for g in gates)+activate))
assert all(r["check"](baseDB)[1]>0 for r in rules)
consts={'radians':'radians','icrs':'icrs','icrf':'icrf','spice-quaternion-style':'S','engineering-quaternion-style':'E'}
def compile_tree(t):
    op,*a=t
    if op=='atom':
        k,*xs=a
        return lambda db,e: tuple(e[x] for x in xs) in db[k]
    if op=='not':
        sub=compile_tree(a[0])
        return lambda db,e:not sub(db,e)
    if op in ('implies','and','or'):
        l,r=map(compile_tree,a)
        if op=='implies':return lambda db,e:not l(db,e) or r(db,e)
        if op=='and':return lambda db,e:l(db,e) and r(db,e)
        return lambda db,e:l(db,e) or r(db,e)
    x,p=a
    sub=compile_tree(p)
    def fn(db,e):
        vs=(sub(db,{**e,x:v}) for v in db['type:'+stem(x)])
        if op=='each':return all(vs)
        if op=='some':return any(vs)
        if op=='at most one':return sum(vs)<=1
        return sum(vs)=={'exactly one':1,'exactly 2':2,'exactly 3':3}[op]
    return fn
compiled=list(map(compile_tree,trees))
def check(db):
    actual=[q(db,consts) for q in compiled]
    oracle=[r['check'](db)[0] for r in rules]
    assert actual==oracle
    return {i for i,v in enumerate(actual) if not v}
assert not check(baseDB)
deps=list(map(keys,trees))
def impacted(delta):
    return {i for i,de in enumerate(deps) if de.intersection(delta)}
def flip(delta):
    db=dict(baseDB)
    for k,row in delta.items():db[k]=db[k]^{tuple(row)}
    return db
src="""import naif.Selective
namespace Stage
def weight (s : List Nat) := s.foldl (fun n i => n + 2^i) 0
def accepts (good : List Nat) (s : List Nat) := good.contains (weight s)
"""
rows=[]
for trial in range(96):
    n=2+trial%4
    delta={k:rng.choice(sorted(sites[k],key=repr)) for k in rng.sample(sorted(sites),n)}
    xs=list(delta)
    scores=[]
    for mask in range(1<<n):
        rest={k:delta[k] for i,k in enumerate(xs) if not (mask>>i)&1}
        failed=check(flip(rest))
        assert failed<=impacted(rest)
        scores.append(sorted(i+1 for i in failed))
    good=[m for m,f in enumerate(scores) if not f]
    best=min(good,key=lambda m:(m.bit_count(),m))
    # An independent breadth-first search uses combinations, with a different tie order.
    repaired=next(s for j in range(n+1) for s in itertools.combinations(range(n),j)
                  if not scores[sum(1<<i for i in s)])
    assert best.bit_count()==len(repaired)
    selected=sorted(repaired,reverse=True)
    proof=''.join('Choice.take (' if j in selected else 'Choice.skip (' for j in range(n))+'Choice.done _'+')'*n
    src+=f"""theorem repair{trial} : optimal (accepts {good}) {list(range(n))} {selected} :=
  minimum _ _ _ ({proof}) (by decide +kernel) (by decide +kernel)
"""
    rows.append(dict(delta=list(delta.items()),affected=sorted(i+1 for i in impacted(delta)),
                     failures=scores,restore=selected))
(out/'Repairs.lean').write_text(src+'end Stage\n')
(out/'trials.json').write_text(json.dumps({'seed':os.environ['AUDIT_SEED'],'tests':rows},indent=1))
assert len({repr(sorted(r['delta'])) for r in rows})==96
print('Trials',len(rows),'subsets',sum(len(r['failures']) for r in rows),'impacted',sum(len(r['affected']) for r in rows),'changed',sum(len(r['failures'][0]) for r in rows),'nontrivial',sum(bool(r['restore']) for r in rows),'partial',sum(0<len(r['restore'])<len(r['delta']) for r in rows))
