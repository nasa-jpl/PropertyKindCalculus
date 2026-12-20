import json,sys,re,pathlib,subprocess
p=pathlib.Path('proof.ndjson')
roots=set(pathlib.Path(sys.argv[1]).read_text().split())
seen=set()
names={0:''}
rows=p.read_text().splitlines()
for line in rows:
    r=json.loads(line)
    if 'str' in r and 'in' in r:
        z=r['str']
        names[r['in']]=(names.get(z['pre'],'?')+'.'+z['str']).lstrip('.')
    if 'thm' in r:
        seen.add(names.get(r['thm']['name']))
assert not (roots-seen), roots-seen
config=dict(export_file_path=str(p),permitted_axioms=['propext','Classical.choice','Quot.sound'],
            nat_extension=True,string_extension=True,unpermitted_axiom_hard_error=True,
            pp_to_stdout=True,print_success_message=True)
pathlib.Path('config.json').write_text(json.dumps(config))
def check():
    return subprocess.run(['nanoda_bin','config.json'],text=True,capture_output=True)
ans=check()
print(ans.stdout,ans.stderr)
assert ans.returncode==0 and 'declarations with no errors' in ans.stdout+ans.stderr and 'pretty printer errors:' not in ans.stdout+ans.stderr
print('roots checked',len(roots))
# Require that an ill-typed replacement proof is actually refused.
last=next(i for i in reversed(range(len(rows))) if 'thm' in json.loads(rows[i]))
r=json.loads(rows[last])
r['thm']['value']=r['thm']['type']
rows[last]=json.dumps(r)
pathlib.Path('bad.ndjson').write_text('\n'.join(rows)+'\n')
config['export_file_path']='bad.ndjson'
pathlib.Path('config.json').write_text(json.dumps(config))
bad=check()
print('Mutated',names[r['thm']['name']],bad.returncode,(bad.stdout+bad.stderr)[:420])
assert bad.returncode>0 and 'self.def_eq(u, v)' in (bad.stdout+bad.stderr)
