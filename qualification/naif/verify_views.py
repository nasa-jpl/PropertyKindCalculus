"""Mutate one proposed binding at a time in an isolated copy, without altering output."""
from project import index
import csv, os, tempfile, shutil
from pathlib import Path
import yaml
here=Path.cwd()
baseline=index()
with tempfile.TemporaryDirectory() as td:
    try:
        os.chdir(td)
        shutil.copytree(here/'out/views',Path('out/views'))
        shutil.copyfile(here/'out/links.csv','out/links.csv')
        for n in range(48):
            p=Path(f'out/views/case-{n//8+1}/ac_sbvr.yaml')
            saved=p.read_bytes()
            x=yaml.safe_load(saved)
            x['bindings'][f'REQUIREMENT-{n%8+1:03d}']['identifier']='wrong-source'
            p.write_text(yaml.safe_dump(x))
            try:index()
            except ValueError as e:
                if str(e)!='wrong node or content':raise
            else:raise ValueError(n)
            p.write_bytes(saved)
        assert index()==baseline
        print('All 48 single misbindings rejected and unchanged index recovered.')
    finally:os.chdir(here)
