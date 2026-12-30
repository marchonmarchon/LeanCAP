"""One Lean compile and kernel replay for an entire directory of spectral examples."""
import json,sys,re,os,subprocess as sp,tempfile
from pathlib import Path
from certify160 import generate
from classify import ROOT

def batch(folder,output,*,comparison=""):
    reports={}
    sections=[]
    headers=set()
    for i,p in enumerate(sorted(Path(folder).glob('*.json'))):
        text=p.read_text()
        source,data=generate(text)
        name='Case'+str(i)
        body=[]
        for line in source.splitlines():
            if line.startswith('import '):headers.add(line)
            else:body.append(line)
        sections.append(('section\n'+'\n'.join(body)+'\nend\n').replace('GlobalCheck',name))
        reports[p.name]=dict(namespace=name,**data)
    if not sections:raise ValueError('empty directory')
    src='\n'.join(sorted(headers))+'\n'+''.join(sections)+comparison
    with tempfile.TemporaryDirectory() as d:
        env=os.environ.copy()
        env['LEAN_PATH']=os.pathsep.join([d,str(ROOT)]+[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p])
        env['ELAN_TOOLCHAIN']=(ROOT/'lean-toolchain').read_text().strip()
        Path(d,'GlobalCheck.lean').write_text(src)
        def run(*args):
            proc=sp.run(['lean','-j2',*args],cwd=d,env=env,text=True,capture_output=True)
            print(proc.stdout,proc.stderr,flush=True)
            proc.check_returncode()
            return proc.stdout
        log=run('-o','GlobalCheck.olean','GlobalCheck.lean')
        for r in reports.values():
            m=re.search("'"+r['namespace']+r"\.result' depends on axioms: \[([^\]]+)\]",log)
            if not m or set(map(str.strip,m[1].split(',')))!={'propext','Classical.choice','Quot.sound'}:
                raise ValueError('axiom audit failed')
        replay=run('--run',str(ROOT/'ReplayGlobal.lean'))
        if not re.search('PASS: 1 modules, [1-9][0-9]* theorem entries replayed',replay):
            raise ValueError('empty replay')
        audit=run(str(ROOT/"AuditBatch.lean"))
        if "PASS batch audit" not in audit:raise ValueError("missing audit")
    out=Path(output)
    out.mkdir(exist_ok=False)
    (out/'GlobalCheck.lean').write_text(src)
    (out/'reports.json').write_text(json.dumps(reports,indent=2))
    print('PASS',len(reports),'case results')

def main():
    import argparse
    ap=argparse.ArgumentParser(prog='leancap batch',description=__doc__)
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    if args.output.exists():
        ap.error('output directory must be new')
    try:
        batch(args.input,args.output)
    except (ValueError,OSError,sp.CalledProcessError) as e:
        ap.error(str(e))

if __name__=='__main__':
    main()
