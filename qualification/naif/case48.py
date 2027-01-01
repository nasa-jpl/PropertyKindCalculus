from make import *
import csv, shutil
dest=out/'face'
(dest/'sbvr').mkdir(parents=True,exist_ok=True)
shutil.copyfile(case/'sbvr/chain.yaml',dest/'sbvr/chain.yaml')
manifest=read('manifest.yaml')
layout=read('ac_layout.yaml')
graph=read('ac_graph.yaml')
bindings=read('ac_sbvr.yaml')
def dump():
    for name,obj in [('manifest',manifest),('ac_layout',layout),('ac_graph',graph),('ac_sbvr',bindings),('sbvr/statements',statements)]:
        (dest/(name+'.yaml')).write_text(yaml.safe_dump(obj,sort_keys=False,allow_unicode=True,width=120))
nodes={n['id']:n for n in graph['nodes']}
edges={e['source']:e for e in graph['edges']}
statements=read('sbvr/statements.yaml')
b=bindings['bindings']
assert set(statements)=={x['identifier'] for x in original}
for x in original:
    n=x['node']
    assert b[n]=={'identifier':x['identifier'],'file':'sbvr/statements.yaml'}
    assert statements[x['identifier']]==nodes[n]['title']==x['statement']
    assert edges[n]['target']=='STRATEGY-004'
manifest['idCounters']['REQUIREMENT']=48
manifest['name']='naif-frames-review-48'
nodes['STRATEGY-004']['title']='Review all 48 obligations across work packages A to D'
nodes['DEFEATER-004']['title']='The 48 bindings have not been accepted as evidence of the complete production model'
nodes['EVIDENCE-007']['title']='The reference models for B and D and the interpretation of the source require review'
annotations=(root.parent/'PropertyKindCalculus/Requirements/RotationAnnotations.lean').read_text()
tags=re.findall(r'attribute \[requirement "R20" (\w+) "([^"]+)"\]\s+([^\n]+)',annotations)
lookup={k:(role,name) for role,k,name in tags}
assert len(lookup)==len(tags)==26 and set(lookup)<=set(byid)
mapping={x['identifier']:x['node'] for x in original}
rows=[]
for i,(r,t) in enumerate(zip(rules,trees),1):
    k=r['id']
    if k not in mapping:
        n=f'REQUIREMENT-{len(mapping)+1:03d}'
        mapping[k]=n
        nodes[n]=dict(nodes['REQUIREMENT-001'],id=n,title=r['text'])
        graph['nodes'].append(nodes[n])
        eid='E-review-'+str(i)
        graph['edges'].append(dict(edges['REQUIREMENT-001'],source=n,id=eid))
        layout['edgeHandles'][eid]=dict(layout['edgeHandles'][edges['REQUIREMENT-001']['id']])
        b[n]=dict(file='sbvr/statements.yaml',identifier=k)
        statements[k]=r['text']
    n=mapping[k]
    nodes[n]['description']=f"Stage.rule{i} ({'package A/C interpretation' if k in lookup else 'B/D reference model only'}). No support status assigned."
    layout['nodePositions'][n]=dict(x=2880+(i-1)%8*380,y=1100+(i-1)//8*440)
    layout['nodeStyle'][n]=dict(width=340,height=400)
    rows.append([n,k,'Stage.rule'+str(i),r['domain'],r['source'],*lookup.get(k,('reference','')),' '.join(sorted(keys(t)))])
for n in ('DEFEATER-004','EVIDENCE-007'):layout['nodePositions'][n]['x']=6020
assert len(graph['nodes'])==len(nodes)==69 and len(graph['edges'])==69
assert len({e['id'] for e in graph['edges']})==69
assert len(rows)==len(statements)==len(b)-1==48
dump()
with (out/'links.csv').open('w') as f:
    w=csv.writer(f)
    w.writerow(['FACE','id','Lean','domain','source','R20 role','R20 declaration','reads'])
    w.writerows(rows)
(out/'queries.json').write_text(json.dumps(dict(zip(byid,trees)),indent=1))
const=['radians','spice-quaternion-style','engineering-quaternion-style','icrf','icrs']
def qlean(t):
    op,*args=t
    if op=='atom':
        k,*xs=args
        vals=[str(const.index(x)) if x in const else v(x) for x in xs]
        return f'(.atom "{k}" [{",".join(vals)}])'
    if op=='not':return '(.pair (fun p _ => ¬ p) '+qlean(args[0])+' '+qlean(args[0])+')'
    if op in ['implies','and','or']:
        f={'and':'And','or':'Or','implies':'(fun p q => p → q)'}[op]
        return f'(.pair {f} {qlean(args[0])} {qlean(args[1])})'
    x,body=args
    how={'each':'allQ','some':'existsQ','exactly one':'singleQ','exactly 2':'twoQ','exactly 3':'threeQ','at most one':'loneQ'}[op]
    guard='(fun p q => p → q)' if op=='each' else 'And'
    return f'(.bind {how} (fun {v(x)} => .pair {guard} (.atom "type:{stem(x)}" [{v(x)}]) {qlean(body)}))'
src="""import naif.Selective
namespace Stage
set_option linter.unusedSimpArgs false
def allQ (p : Nat → Prop) := ∀ i, p i
def existsQ (p : Nat → Prop) := ∃ i, p i
def loneQ (p : Nat → Prop) := ∀ i j, p i → p j → i = j
def singleQ (p : Nat → Prop) := existsQ p ∧ loneQ p
def twoQ (p : Nat → Prop) := ∃ i j, i ≠ j ∧ ∀ x, p x ↔ x = i ∨ x = j
def threeQ (p : Nat → Prop) := ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ∀ x, p x ↔ x = i ∨ x = j ∨ x = k
"""
for i,t in enumerate(trees,1):
    ks=' ∨ '.join('k = "'+k+'"' for k in sorted(keys(t)))
    src+=f"""
-- {rows[i-1][0]} {rows[i-1][1]}
def query{i} : Query := {qlean(t)}
theorem impact{i} (k : String) : (query{i}.reads k) ↔ ({ks}) := by
  simp only [query{i}, Query.reads, exists_const]
  <;> simp only [or_assoc, or_comm, or_left_comm, or_self, or_self_left]
"""
(out/'Impact.lean').write_text(src+'end Stage\n')
build()
