"""Parse the pinned subset into ordered trees. Fail on unsupported readings."""
from read_rules import *
from functools import reduce
from copy import deepcopy
from pathlib import Path

def term(s):
    if s.startswith('it is not the case that '):
        return ['not',term(s.removeprefix('it is not the case that '))]
    if ' or ' in s:
        a,*bs=s.split(' or ')
        return reduce(lambda x,y:['or',x,y],[term(a)]+[term(a.split(' states ')[0]+' '+v) for v in bs])
    m=quant.search(s)
    if m:
        how,t,v=m.groups()
        return [how,v,term(s[:m.start()]+t+s[m.end():])]
    tags=set()
    atom(s,tags)
    name,=tags
    args=re.findall(r'\{([\w-]+)\}',s)
    if name.startswith('is:'):args.pop()
    if ' is represented by ' in s:args.reverse()
    return ['atom',name,*args]

def parse(t):
    s=tokens(t.removeprefix('it is necessary that '))
    xs=[]
    while (m:=re.match(r'each \{([\w-]+)\}, ',s)):
        xs.append(m[1]);s=s[m.end():]
    if s.startswith('if '):
        h,s=s[3:].split(', then ')
        pre=reduce(lambda x,y:['and',x,y],map(term,re.split(r' and (?=the \{[^}]+\} (?:is |represents |has |states ))',h)))
        tree=['implies',pre,term(s)]
    elif (m:=re.match(r'(each|no) \{([\w-]+)\} ',s)):
        xs.append(m[2])
        tree=term(s[len(m[1])+1:])
        if m[1]=='no':tree=['not',tree]
    else:tree=term(s)
    for x in reversed(xs):tree=['each',x,tree]
    return tree

def face(t):
    if 'quant' in t:
        v=t['var'].replace('#','')
        assert stem(v)==t['over']
        q=t['quant']
        if v=='radians':
            assert q=='each'
            return face(t['body']) # singleton designated unit
        return ['exactly one' if q=={'exactly':1} else q,v,face(t['body'])]
    if 'instance' in t:return ['atom','is:'+t['of'],t['instance'].replace('#','')]
    if 'atomic' in t:
        if 'bind' in t:
            bs=sorted(t['bind'],key=lambda b:b['role'])
            assert [b['role'] for b in bs]==[1,2,3]
            args=[b['var'] for b in bs]
        else:args=t['args']
        return ['atom',t['atomic'],*[x.replace('#','') for x in args]]
    op,=t
    assert op in ('and','or','implies') and len(t[op])==2
    return [op,*map(face,t[op])]

def keys(t):
    op,*a=t
    if op=='atom':return {a[0]}
    if op=='not':return keys(a[0])
    if op in ('and','or','implies'):return keys(a[0])|keys(a[1])
    return {'type:'+stem(a[0])}|keys(a[1])

trees=[parse(r['text']) for r in rules]
for r,t in zip(rules,trees):
    assert set(r['read'])=={k for k in keys(t) if not k.startswith('type:')}
root=base.parent
case=root/'face'
def read(p):return yaml.safe_load((case/p).read_text())
original=read('ac_sbvr.formulations.yaml')['formulations']
byid={r['id']:i for i,r in enumerate(rules)}
assert len(original)==len({x['node'] for x in original})==8
for x in original:
    i=byid[x['identifier']]
    assert x['statement']==rules[i]['text'] and x['link']=='content'
    assert face(x['formulation']['necessity'])==trees[i],(i,x['node'],face(x['formulation']['necessity']),trees[i])
if __name__=='__main__':
    for i,t in enumerate(trees,1): print(i,t)
