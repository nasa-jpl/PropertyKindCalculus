"""Isolated review projections. Never write the owner case or combine support verdicts."""
from pathlib import Path
import csv, yaml, shutil, argparse, subprocess
from copy import deepcopy

def read(path):
    class Unique(yaml.SafeLoader):
        def construct_mapping(self,node,deep=False):
            obj=super().construct_mapping(node,deep)
            if len(obj)!=len(node.value):
                raise ValueError(f'duplicate key in {path}')
            return obj
    return yaml.load(path.read_text(),Loader=Unique)

def require(ok,reason):
    if not ok:raise ValueError(reason)

def prepare(source,out,face_eval=None):
    case=source/'face'
    full=out/'face'
    rules={}
    for d in ('rotation','quaternion','frame'):
        vs=read(source/'domains'/d/'requirements.yaml')['vocabularies']
        for r in vs[-1]['rules']:
            require(r['id'] not in rules,'repeated requirement ID')
            rules[r['id']]=r['text']
    ledger=list(csv.DictReader((out/'links.csv').open()))
    require(len(rules)==len(ledger)==48,'incomplete inputs')
    require([x['id'] for x in ledger]==list(rules),'order or ID drift')
    ids={r['FACE']:r['id'] for r in ledger}
    require(set(ids)=={f'REQUIREMENT-{n:03d}' for n in range(1,49)},'node collision')
    graph=read(case/'ac_graph.yaml')
    original=read(case/'ac_sbvr.yaml')['bindings']
    require(len(graph['nodes'])==len(graph['edges'])==29,'template changed')
    require(read(full/'sbvr/statements.yaml')==rules,'stale generated statements')
    require(read(case/'sbvr/statements.yaml')=={ids[k]:rules[ids[k]] for k in original if k!='__case__'},'source mismatch')
    expanded=read(full/'ac_sbvr.yaml')['bindings']
    require(set(expanded)==set(ids)|{'__case__'},'incomplete bindings')
    for k,obj in original.items():require(expanded[k]==obj,'changed upstream slot')
    for i,row in enumerate(ledger,1):
        require(row['Lean']==f'Stage.rule{i}','Lean reference mismatch')
        require(expanded[row['FACE']]==dict(file='sbvr/statements.yaml',identifier=row['id']),'wrong binding')
    work=out/'views'
    require(not work.exists() or not any(work.iterdir()), "use a fresh output directory for views")
    work.mkdir(exist_ok=True)
    shutil.copytree(source/'domains',work/'domains',dirs_exist_ok=True)
    index=[]
    for batch in range(6):
        name=f'case-{batch+1}'
        folder=work/name
        folder.mkdir(exist_ok=True)
        (folder/'sbvr').mkdir(exist_ok=True)
        for rel in ['sbvr/chain.yaml','ac_layout.yaml']:
            shutil.copyfile(case/rel,folder/rel)
        g=deepcopy(graph)
        m=read(case/'manifest.yaml')
        m['name']=f'naif-review-projection-{batch+1}'
        m['description']='Review view only. No conclusion about overall support.'
        b=read(case/'ac_sbvr.yaml')
        statements={}
        for node in g['nodes']:
            slot=node['id']
            if slot=='STRATEGY-004':node['title']=f'Review eight obligations in view {batch+1} of 6'
            if slot=='DEFEATER-004':node['title']='The 48 obligations have not been accepted as production evidence'
            if slot=='EVIDENCE-007':node['title']='Review of B and D reference types and the interpretation is outstanding'
            if node['kind']!='REQUIREMENT':continue
            global_id=f'REQUIREMENT-{batch*8+int(slot[-3:]):03d}'
            rid=ids[global_id]
            pos=list(rules).index(rid)+1
            require(rid not in statements,'duplicate projected ID')
            statements[rid]=rules[rid]
            node['title']=rules[rid]
            node['description']=f"{global_id} / Stage.rule{pos}. For review only."
            b['bindings'][slot]['identifier']=rid
            index.append([name,slot,global_id,rid,pos])
        for rel,doc in [('ac_graph',g),('manifest',m),('ac_sbvr',b),('sbvr/statements',statements)]:
            path=folder/(rel+'.yaml')
            path.write_text(yaml.safe_dump(doc,sort_keys=False,allow_unicode=True,width=110))
            require(read(path)==doc,'round trip failed')
        require((folder/'sbvr'/read(folder/'sbvr/chain.yaml')['imports'][0]['file']).resolve()==(work/'domains/frame/requirements.yaml').resolve(),'broken import')
        require(len(statements)==8 and g['edges']==graph['edges'],'graph drift')
        if face_eval:
            for args in [['--formulations',folder],['--formulations',folder,'--check']]:
                subprocess.run([face_eval,*args],check=True,timeout=180)
            fs=read(folder/'ac_sbvr.formulations.yaml')['formulations']
            require(len(fs)==8 and {x['identifier'] for x in fs}==set(statements),'incomplete formulations')
            for x in fs:
                require(x['link']=='content' and x['modality']=='necessity' and
                        x['statement']==statements[x['identifier']] and
                        x['identifier']==b['bindings'][x['node']]['identifier'] and
                        x['file']=='sbvr/statements.yaml' and x['formulation']['necessity'],'invalid content link')
            result=subprocess.run([face_eval,folder],capture_output=True,text=True,check=True,timeout=180)
            (folder/'evaluation.yaml').write_text(result.stdout)
            require(read(folder/'evaluation.yaml')['consistent'] is True,'inconsistent case')
    require(len(index)==len({x[3] for x in index})==48,'lost or repeated obligation')
    index.sort()
    with (work/'index.csv').open('w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['view','local slot','global node','rule','Lean index'])
        w.writerows(index)
    print('6 views, 29 nodes and 29 edges each, 48 distinct obligations')
    print('Native evaluation completed' if face_eval else 'Native evaluation UNAVAILABLE in structural mode')
    return index

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('naif',type=Path)
    p.add_argument('out',type=Path)
    modes=p.add_mutually_exclusive_group(required=True)
    modes.add_argument('--face-eval',type=Path)
    modes.add_argument('--structural-only',action='store_true')
    args=p.parse_args()
    prepare(args.naif,args.out,args.face_eval.resolve() if args.face_eval else None)
