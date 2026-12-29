"""Run from the release root with the installed Python."""
import os,sys,json,subprocess,tempfile
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import cap10
def cli(*a):
    return subprocess.run([sys.executable,'leancap',*a],capture_output=True,text=True,env=dict(os.environ,PATH=''))
def reject(*args):
    r=cli(*args,'--json')
    assert r.returncode==1,(r.stdout,r.stderr)
    j=json.loads(r.stdout)
    assert not j['verified'] and not j['branch_verified'] and j['local_folds'] is None and j['exact_count'] is None
    print(*args,j['error'][:85])
    return j
for cmd in ['verify','check-path','count-path']:
    cert='rc/rational.'+('fold' if cmd=='verify' else 'path')+'.json'
    assert '--model' in reject(cmd,cert)['error']
    assert 'model' in reject(cmd,cert,'--model','examples110/hidden.json')['error']
    assert reject(cmd,cert,'--model','rc/rational.json')['model_bound']
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'candidate.json'
    c=cap10.load('rc/rational.fold.json')
    c['radius']=0
    p.write_text(json.dumps(c))
    assert 'radius' in reject('verify',p,'--model','rc/rational.json')['error']
    c=cap10.load('rc/rational.fold.json')
    c['model']=json.loads(json.dumps(c['model']).replace('"y"','"v_x"'))
    c['sha256']=cap10.digest(c['model'])
    p.write_text(json.dumps(c))
    r=cli('inspect',p)
    print(r.stdout)
    assert r.returncode==0
    for s in ['state[0](x)','state[1](v_x)','tangent[0](x)','tangent[1](v_x)','parameter(p)']:
        assert r.stdout.count(s)==1
print('PASS research regressions')
