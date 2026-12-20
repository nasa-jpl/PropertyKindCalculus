"""Interpreter for the restricted sentence patterns used by the pinned Stage 1 files.
Unsupported sentences are errors. This is independent of the official SBVR tools.
"""
import hashlib,itertools,json,re,sys
from pathlib import Path
import yaml
assert __debug__
base=Path(sys.argv[1] if len(sys.argv)>1 else '.')/'requirements/naif/domains'
terms={}; parents={}; wording=[]; rules=[]; docs={}
def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
for domain,count in [('rotation',14),('quaternion',19),('frame',15)]:
    root=base/domain
    for doc in json.loads((root/'corpus.json').read_text())['documents']:
        assert digest(root/doc['text'])==doc['textSha256']
        assert digest(root/doc['file'])==doc['sha256']
        assert docs.setdefault(doc['id'],doc['sha256'])==doc['sha256']
    for file in ['vocabulary','requirements']:
        data=yaml.safe_load((root/(file+'.yaml')).read_text())
        for o in data.get('generalizes',[]): parents.setdefault(o['category'],set()).add(o['general'])
        for v in data['vocabularies']:
            for n in v.get('designations',[]): terms[n['signifier']]=n['concept']
            for w in v.get('wordings',[]): wording.append(w)
    actual=v['rules']
    assert len(actual)==count
    lines=(root/'requirements.md').read_text().splitlines()
    assert [x for x in lines if x.startswith('- it is necessary')] == ['- '+r['text']+' ('+r['source']+')' for r in actual]
    rules.extend(dict(r,domain=domain) for r in actual)
assert len({r['id'] for r in rules})==48
def isa(a,b): return a==b or any(isa(c,b) for c in parents.get(a,()))
def stem(x): return x.rstrip('123')
# A typed atom retains the roles of its surface wording, even for inverse wordings.
wordings=set()
for w in wording:
    ts=w['template']
    pattern=''.join(x.get('text','@') for x in ts)
    types=tuple(stem(x['role']) for x in ts if 'role' in x)
    wordings.add((pattern,types,w['verb']))
N=re.compile(r'(?<![\w-])('+'|'.join(map(re.escape,sorted(terms,key=len,reverse=True)))+r')([123]?)(?![\w-])')
def tokens(s):
    return (N.sub(lambda m:"{"+terms[m[1]]+m[2]+"}",s).replace("{determinant} one","determinant one").replace("{matrix-product} of","matrix product of").replace("{transpose} of","transpose of").replace("{quaternion-product} of","SPICE quaternion product of").replace("{quaternion-conjugate} of","conjugate of"))
def atom(s,used):
    s=re.sub(r'\b(?:the|a|an) (?=\{)','',s)
    xs=re.findall(r'\{([\w-]+)\}',s)
    phrase=re.sub(r'\{[\w-]+\}','@',s)
    if phrase=='@ is @':
        name='is:'+stem(xs.pop())
    else:
        matches=[name for literal,types,name in wordings if phrase==literal and
                 len(xs)==len(types) and all(isa(stem(a),b) for a,b in zip(xs,types))]
        if len(matches)!=1: raise ValueError((s,phrase,xs,matches))
        name=matches[0]
        if phrase=='@ is represented by @': xs.reverse()
    used.add(name)
    return lambda env,db:tuple(env[x] for x in xs) in db[name]
quant=re.compile(r'(exactly one|exactly [23]|some|at most one) (\{([\w-]+)\})')
def clause(s,used):
    neg='it is not the case that '
    if s.startswith(neg):
        q=clause(s[len(neg):],used)
        return lambda e,d:not q(e,d)
    if ' or ' in s:
        first,*tail=s.split(' or ')
        left=first.split(' states ')[0]
        qs=[clause(t,used) for t in [first]+[left+' '+v for v in tail]]
        return lambda e,d:any(q(e,d) for q in qs)
    m=quant.search(s)
    if not m: return atom(s,used)
    how,token,var=m.groups()
    pred=atom(s[:m.start()]+token+s[m.end():],used)
    def check(env,db):
        assert var not in env
        n=sum(pred({**env,var:x},db) for x in db['type:'+var])
        return n>0 if how=='some' else n<=1 if how=='at most one' else n=={'exactly one':1,'exactly 2':2,'exactly 3':3}[how]
    return check
def compile_rule(text):
    prefix='it is necessary that '
    assert text.startswith(prefix)
    s=tokens(text[len(prefix):])
    used=set(); xs=[]
    while (m:=re.match(r'each \{([\w-]+)\}, ',s)):
        xs.append(m[1]); s=s[m.end():]
    conditions=[]
    if s.startswith('if '):
        before,s=s[3:].split(', then ')
        # "and" within a ternary atom separates two roles, not two antecedents.
        conditions=[clause(t,used) for t in re.split(r' and (?=the \{[^}]+\} (?:is |represents |has |states ))',before)]
    negative=s.startswith('no ')
    if (m:=re.match(r'(each|no) \{([\w-]+)\} ',s)):
        xs.append(m[2]); s=s[len(m[1])+1:]
    pred=clause(s,used)
    def evaluate(db):
        fired=0
        for row in itertools.product(*(db['type:'+stem(x)] for x in xs)):
            env=dict(zip(xs,row),radians='radians',icrs='icrs',icrf='icrf',
                     **{'spice-quaternion-style':'S','engineering-quaternion-style':'E'})
            if all(q(env,db) for q in conditions):
                fired+=1
                if pred(env,db)==negative: return False,fired
        return True,fired
    return evaluate,sorted(used)
for r in rules:
    r['check'],r['read']=compile_rule(r['text'])
if __name__=='__main__':
    for r in rules:print(r['id'],r['read'])
