from case48 import *
from challenge import check,baseDB,compiled,consts,compile_tree
def validate(g,bs,st):
    nd={n['id']:n for n in g['nodes'] if n['kind']=='REQUIREMENT'}
    assert set(nd)==set(mapping.values())
    assert set(st)==set(mapping)
    assert set(bs['bindings'])==set(nd)|{'__case__'}
    assert len(g['edges'])==69
    for k,n in mapping.items():
        assert st[k]==nd[n]['title']==rules[byid[k]]['text']
        assert bs['bindings'][n]=={'identifier':k,'file':'sbvr/statements.yaml'}
        assert [e['target'] for e in g['edges'] if e['source']==n and not e['is_attack']]==['STRATEGY-004']
        assert nd[n]['description'].startswith(f"Stage.rule{byid[k]+1} ")
validate(graph,bindings,dict(reversed(list(statements.items()))))
for k,n in mapping.items():
    for kind in range(3):
        g,bs,st=deepcopy((graph,bindings,statements))
        if kind==0:st[k]+=' changed'
        if kind==1:bs['bindings'][n]['identifier']='wrong'
        if kind==2:next(e for e in g['edges'] if e['source']==n)['target']='CLAIM-001'
        try:validate(g,bs,st)
        except AssertionError:continue
        raise ValueError((k,kind))
print('144/144 stale statements, misbindings and wrong edges rejected. Key order accepted.')
# Keep the ID and sentence. Alter only the ordered roles in the formal payload.
bad=deepcopy(next(x for x in original if x['node']=='REQUIREMENT-006'))
def reverse(x):
    if isinstance(x,list):return sum(map(reverse,x))
    if not isinstance(x,dict):return 0
    if x.get('atomic')=='isMatrixProductOf':
        b,c=sorted(x['bind'],key=lambda y:y['role'])[1:]
        b['var'],c['var']=c['var'],b['var']
        return 1
    return sum(map(reverse,x.values()))
assert reverse(bad)==1
tainted=face(bad['formulation']['necessity'])
assert tainted!=trees[26] and keys(tainted)==keys(trees[26])
src="""import PropertyKindCalculus.FrameQuaternion
open PropertyKindCalculus
namespace Stage
def reversedRule (R : Type) [Lean.Grind.CommRing R] : Prop := """+lean(tainted)+'\n'
(out/'Control.lean').write_text(src+Path('witness.txt').read_text())
# One fault per rule in the logical form, checked at the satisfying baseline.
# Negate only the conclusion under the original universal binders and antecedent.
for i,orig in enumerate(trees):
    outer=[deepcopy(orig)]
    ref=outer
    while ref[-1][0] in ('each','implies'):ref=ref[-1]
    ref[-1]=['not',ref[-1]]
    assert not compile_tree(outer[0])(baseDB,consts),rules[i]['id']
print('48/48 changed conclusions rejected on the satisfying model')
