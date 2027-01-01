"""Finite relational scope. Lift the vocabulary to CNF, replay SAT results in read_rules."""
from read_rules import *
from itertools import product,combinations
from functools import lru_cache
import subprocess
# A small separate scope for logical independence. There are no numerical axioms here.
# One extra matrix and SPICE element allow non-rotations and non-units.
D={}
def sorts(names,values):
    for n in names.split():D[n]=tuple(values)
sorts('rotation',range(2))
sorts('rotation-matrix',range(1 if '--thin' in sys.argv else 2))
sorts('matrix',range(3))
sorts('coordinate-system-rotation counterclockwise-rotation',[1])
sorts('coordinate-axis angle rotation-angle euler-angle',range(3))
sorts('angle-unit',['radians','degrees','arcseconds','arcminutes','hourangle','minuteangle','secondangle'])
sorts('right-handed-basis',[0,1])
sorts('quaternion scalar-part vector-part',range(7))
sorts('spice-quaternion',range(5))
sorts('engineering-quaternion',[5,0]) # membership of 0 is optional
sorts('unit-quaternion',[5])
sorts('quaternion-style','SE')
sorts('reference-frame frame-name frame-id-code frame-origin',['A','B','C','icrf','J2000'])
sorts('frame-class',[1,4])
sorts('inertial-frame',['J2000','icrf'])
sorts('relative-frame',['J2000','icrf'])
sorts('fixed-offset-frame',['A','B','C','icrf']) # membership of icrf is optional
sorts('frame-definition',['A','B','C'])
optional={('engineering-quaternion',0),('fixed-offset-frame','icrf')}
fixed=dict(radians='radians',icrs='icrs',icrf='icrf',
           **{'spice-quaternion-style':'S','engineering-quaternion-style':'E'})
cnf=[[1]]
circuit={}
count=1
atoms={}
def new():
    global count
    count+=1
    return count
def lit(key,row):
    if key=='is:rotation-matrix':return 1 if row[0] in D['rotation-matrix'] else -1
    if key in ('is:engineering-quaternion','is:fixed-offset-frame') and (key[3:],row[0]) not in optional:return 1 if row[0] in D[key[3:]] else -1
    if (key,row) not in atoms:atoms[key,row]=new()
    return atoms[key,row]
def land(xs):
    xs=list(dict.fromkeys(x for x in xs if x!=1))
    if not xs:return 1
    if -1 in xs:return -1
    if len(xs)==1:return xs[0]
    a=new()
    circuit[a]=tuple(xs)
    cnf.extend([-a,x] for x in xs)
    cnf.append([a]+[-x for x in xs])
    return a
def lor(xs):return -land(-x for x in xs)
def member(n,v):
    return lit('is:'+n,(v,)) if (n,v) in optional else 1
def role(s):
    # Reuse vocabulary resolution. Capture which relational tuple is requested.
    names=set()
    f=atom(s,names)
    k,=names
    class Capture:
        def __contains__(self,row):
            self.row=row
            return True
    def get(e):
        c=Capture()
        f(e,{k:c})
        return lit(k,c.row)
    return get
def card(vals,how):
    if how=='some':return lor(vals)
    n={'exactly one':1,'exactly 2':2,'exactly 3':3,'at most one':1}[how]
    tests=[-land(a) for a in combinations(vals,n+1)]
    if how!='at most one':
        tests += [lor(a) for a in combinations(vals,len(vals)-n+1)] if n<=len(vals) else [-1]
    return land(tests)
def form(s):
    if s.startswith('it is not the case that '):
        p=form(s[len('it is not the case that '):])
        return lambda e:-p(e)
    if ' or ' in s:
        a,*bs=s.split(' or ')
        ps=[form(a)]+[form(a.split(' states ')[0]+' '+b) for b in bs]
        return lambda e:lor(p(e) for p in ps)
    m=quant.search(s)
    if not m:return role(s)
    how,t,x=m.groups()
    p=role(s[:m.start()]+t+s[m.end():])
    return lambda e:card([land([member(x,v),p({**e,x:v})]) for v in D[x]],how)
roles={}
def ground(r):
    s=tokens(r['text'].removeprefix('it is necessary that '))
    xs=re.findall(r'each \{([\w-]+)\}, ',s)
    s=re.sub(r'each \{[\w-]+\}, ','',s)
    guards=[]
    if s.startswith('if '):
        g,s=s[3:].split(', then ')
        guards=[form(t) for t in re.split(r' and (?=the \{[^}]+\} (?:is |represents |has |states ))',g)]
    neg=s.startswith('no ')
    if m:=re.match(r'(each|no) \{([\w-]+)\} ',s):
        xs.append(m[2]); s=s[len(m[1])+1:]
    test=form(s)
    facts=[]
    for row in product(*(D[stem(x)] for x in xs)):
        e=dict(zip(xs,row),**fixed)
        guard=[member(stem(x),v) for x,v in zip(xs,row)]+[p(e) for p in guards]
        val=test(e)
        facts.append(lor([-v for v in guard]+[-val if neg else val]))
    return land(facts)
ids=[r['id'] for r in rules]
gates=[ground(r) for r in rules]
# Quantification omits inactive members. Also forbid off-domain facts so
# changing a hidden tuple never counts as a second interpretation.
for (k,row),v in list(atoms.items()):
    if k in ('(fixed-offset-frame)(isOffsetFrom)(relative-frame)','hasFrameDefinition'):
        cnf.append([-v,member('fixed-offset-frame',row[0])])
    if k=='convertsVectors':cnf.append([-v,member('fixed-offset-frame',row[1])])
    if k=='(engineering-quaternion)(isEquivalentTo)(spice-quaternion)':
        cnf.append([-v,member('engineering-quaternion',row[0])])
# Inactive categories cannot acquire spurious tuples in predicates involving that type.
# All tuples queried by the concrete interpreter carry the appropriate type guard.
def database(true):
    d={'type:'+n:tuple(v for v in vs if member(n,v) in true) for n,vs in D.items()}
    for n in D:d['is:'+n]={(v,) for v in d['type:'+n]}
    for (k,row),var in atoms.items():
        d.setdefault(k,set())
        if var in true:d[k].add(row)
    return d
def line(c):return (' '.join(map(str,c))+' 0\n').encode()
body=b''.join(map(line,cnf))
@lru_cache(None)
def solve(extra):
    b=('p cnf %d %d\n'%(count,len(cnf)+len(extra))).encode()+body+b''.join(map(line,extra))
    p=subprocess.run(['cadical','-q'],input=b,capture_output=True,timeout=30)
    if p.returncode==20:
        assert b's UNSATISFIABLE' in p.stdout
        return None
    assert p.returncode==10 and b's SATISFIABLE' in p.stdout,p.stderr
    val={int(v) for l in p.stdout.splitlines() if l.startswith(b'v ') for v in l.split()[1:]}
    assert all(any(x in val for x in c) for c in itertools.chain(cnf,extra))
    db=database(val)
    # Recheck every clause, including all those the solver was free to violate.
    for r,g in zip(rules,gates):
        ok,active=r['check'](db)
        assert ok==(g in val),(r['id'],ok,active,g in val)
    return frozenset(x for x in val if x>0)
U=frozenset(range(len(ids)))
def query(keep,goals):
    return solve(tuple((gates[i],) for i in sorted(keep))+(tuple(-gates[i] for i in sorted(goals)),))
def violations(model):return frozenset(i for i,g in enumerate(gates) if (g in model if g>0 else -g not in model)==False)
def names(ix):return [ids[i] for i in sorted(ix)]
def minima(conflicts):
    # A shortest hitting set must hit the first outstanding conflict. Recurse on the rest.
    if not conflicts:return frozenset()
    edge=min(conflicts,key=lambda t:(len(t),sorted(t)))
    return min((minima([c for c in conflicts if i not in c])|{i} for i in sorted(edge)),
               key=lambda t:(len(t),sorted(t)))
def restore(keep,goals):
    conflicts=[]
    while True:
        repair=minima(conflicts)
        v=query(keep|repair,goals)
        if v is None:return repair,conflicts
        hit=violations(v)&goals
        assert hit and not hit&(keep|repair)
        conflicts.append(hit)
if __name__=='__main__':
    print(count,len(cnf),len(atoms))
    assert solve(tuple((g,) for g in gates))
    for i in sorted(U):
        print(i,ids[i],query(U-{i},{i}) is not None,flush=True)
