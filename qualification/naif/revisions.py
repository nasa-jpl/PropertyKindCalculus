"""Independent input edits in surface syntax. Use the next commit for selection.
The first suite's relation changes remain frozen and are not reselected.
"""
from syntax48 import *
from challenge import baseDB,compile_tree,consts,flip,rows
import random,os
from collections import Counter
seed=os.environ['REVISION_SEED']
rng=random.Random(seed)
def variants(s):
    for m in re.finditer(r'exactly one|some|at most one|exactly [23]',s):
        for other in ('some','exactly one','exactly 2','exactly 3','at most one'):
            if m[0]!=other:
                yield 'cardinality',s[:m.start()]+other+s[m.end():]
    if ', then ' in s:
        p,q=s.split(', then ')
        neg='it is not the case that '
        yield 'polarity',p+', then '+(q[len(neg):] if q.startswith(neg) else neg+q)
        # Swaps preserve the roles' types and the unordered dependency set.
        for literal in ('rotation matrix2 and the rotation matrix3','rotation2 with the rotation3',
                        'SPICE quaternion2 and the SPICE quaternion3',
                        'rotation matrix1 and the rotation matrix2'):
            if literal in p:
                a,b=re.findall('[123]',literal)
                yield 'order',p.replace(literal,literal.translate(str.maketrans(a+b,b+a)))+', then '+q
    elif s.startswith('it is necessary that each ') and ',' not in s:
        yield 'polarity',s.replace('that each ','that no ',1)
    elif s.startswith('it is necessary that no '):
        yield 'polarity',s.replace('that no ','that each ',1)
    elif 'ICRF' in s:
        yield 'polarity',s.replace('that ICRF','that it is not the case that ICRF')
def invalidate(old,new,changes):
    return {i for i,(t,u) in enumerate(zip(old,new,strict=True)) if t!=u or keys(t)&changes}
report=[]
for i,r in enumerate(rules):
    options=list(variants(r['text']))
    assert options,r['id']
    bykind={}
    for kind,s in options:bykind.setdefault(kind,[]).append(s)
    for kind,opts in bykind.items():
        edited=rng.choice(opts)
        expected,rels=compile_rule(edited)
        revised=parse(edited)
        assert set(rels)==set(r['read']) and keys(revised)==keys(trees[i])
        alt=trees.copy()
        alt[i]=revised
        assert invalidate(trees,alt,set())=={i}
        candidate=compile_tree(revised)
        changed=0
        for j in [None]+rng.sample(rows,8):
            delta={} if j is None else dict(j['delta'])
            db=flip(delta)
            a=expected(db)[0]
            assert a==candidate(db,consts)
            changed+=int(a!=r['check'](db)[0])
            dirty=invalidate(trees,alt,set(delta))
            assert all(k in dirty or rule['check'](db)[0] for k,rule in enumerate(rules))
        report.append(dict(id=r['id'],kind=kind,text=edited,different=changed))
# Change object order in the actual FACE payloads without changing their meaning.
for x in original:
    i=byid[x['identifier']]
    q=x['formulation']['necessity']
    assert face(json.loads(json.dumps(q,sort_keys=True)))==trees[i]
    # Change one typed logical connective or quantifier without changing the prose.
    z=deepcopy(q)
    assert z['quant']=='each'
    z['quant']='some'
    alt=trees.copy()
    alt[i]=face(z)
    assert invalidate(trees,alt,set())=={i} and keys(alt[i])==keys(trees[i])
print('8 FACE quantifier edits invalidated, 8 order-only controls reused')
print(len(report),'formula revisions across',len(set(x['id'] for x in report)),'rules',Counter(x['kind'] for x in report))
print('witnessed verdict changes for',sum(x['different']>0 for x in report),'revisions')
Path('out/revisions.json').write_text(json.dumps(dict(seed=seed,results=report),indent=1))
