"""Parent-side checker for a fresh local invocation. Never execute imported evidence."""
import json,os,subprocess,sys,tempfile
from pathlib import Path
from fractions import Fraction
from .record import digest,wire

SCOPES={
'planar-polynomial-spectrum':'Equilibrium and linearization of this explicit planar polynomial only',
'exact-matrix-spectrum':'Continuous-time spectrum of this literal matrix only',
'triangular-matrix-spectrum':'Continuous-time spectrum of this exact triangular matrix only',
'lyapunov-matrix-stability':'Strict continuous-time spectral stability of this exact matrix only',
'exact-matrix-growth':'A characteristic root of this exact continuous-time matrix has strictly positive real part',
'exact-matrix-neutral':'Nonpositive real parts with an imaginary-axis root. Polynomial growth remains possible',
'polynomial-linearization':'Exact equilibrium and Jacobian spectrum of this literal polynomial system only',
'rational-linearization':'Original domain near this equilibrium and continuous-time Jacobian spectrum only',
'interval-enclosure':'Defined throughout the supplied closed box and bounded by the reported interval',
'root-isolation':'Defined on the supplied closed interval with exactly one distinct root per bracket and no others there'}

def unique(items):
    if len(dict(items))!=len(items):raise ValueError('Duplicate evidence key')
    return dict(items)

def inspect_result(core,folder,rec,raw,label,pin,route,version):
    def require(ok,msg):
        if not ok:raise ValueError('Evidence mismatch. '+msg)
    proof=(folder/'Certificate.lean').read_bytes()
    require((folder/'model.ld').read_bytes()==raw,'literal')
    # Regenerate only the deterministic suffix using installed template code.
    code="""import sys
sys.path.insert(0,'.')
import verify
data=sys.stdin.buffer.read()
_,end=verify.statement(data,sys.argv[1])
verify.check_claim(data,sys.argv[1],end)
sys.stdout.buffer.write(end.encode())"""
    cmd=subprocess.run([sys.executable,'-I','-B','-c',code,label],cwd=core,input=raw,capture_output=True,timeout=120)
    suffix=cmd.stdout
    require(cmd.returncode==0 and suffix and proof.endswith(suffix) and digest(proof[:-len(suffix)])==pin,'template or prefix')
    lean=subprocess.check_output(['lean','--version'],cwd=core,timeout=30).decode().strip()
    require(lean.startswith('Lean (version 4.28.0,'),'toolchain')
    lines=(folder/'compiler.log').read_text(encoding='utf8').splitlines()
    ax=[v for v in lines if v.startswith("'explicit_model' depends on axioms: ")]
    require(len(ax)==1 and ax[0].endswith(']'),'axioms')
    axioms=ax[0].split('[',1)[1][:-1]
    require(set(axioms.split(', '))=={'propext','Classical.choice','Quot.sound'},'axioms')
    lit=raw.decode('ascii')
    expected=dict(version=version,capability=route,scope=SCOPES[route],model=lit,label=label,
                  model_sha256=digest(raw),proof_sha256=digest(proof),core_sha256=pin,lean=lean,
                  axioms=axioms,translation_verified=False,runtime_verified=False,paper_verified=False)
    def values(tag):return [v[len(tag)+1:] for v in lines if v.startswith(tag+' ')]
    table=raw.startswith((b'P ',b'R ',b'I ')) or (raw.startswith(b'M ') and raw.count(b';')>=3)
    require(values('MODEL')==([lit] if table else []),'rendered model')
    jac=values('JAC')
    if raw.startswith((b'P ',b'R ')):
        require(len(jac)==1,'Jacobian')
        expected['jacobian']='M : '+jac[0]
    else:require(not jac,'unexpected Jacobian')
    boxes=values('BOXES')
    if raw.startswith(b'I '):
        require(len(boxes)==1,'box output')
        count,_,rows=boxes[0].partition(' ')
        result=[]
        for row in rows.split(' ; ') if rows else []:
            a,b,c,d=map(int,row.split())
            require(b>0 and d>0 and a*d<=b*c,'bounds')
            result.append([str(Fraction(a,b)),str(Fraction(c,d))])
        require(count==str(len(result)) and (label=='isolated' or count=='1'),'box count')
        expected['bounds' if label=='enclosed' else 'brackets']=result
    else:require(not boxes,'unexpected boxes')
    disk=json.loads((folder/'model-receipt.json').read_bytes(),object_pairs_hook=unique)
    require(wire(rec)==wire(disk)==wire(expected),'receipt fields')
    # Replay the regenerated and pinned bytes in a fresh directory.
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'Certificate.lean'
        path.write_bytes(proof)
        cmd=['lean'] if os.getenv('LEAN_PATH') or not (core/'.lake').is_dir() else ['lake','env','lean']
        replay=subprocess.run(cmd+['-j2','-s65536',str(path)],cwd=core,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT,timeout=350)
        def facts(ls):
            return [v for v in ls if v.startswith(("'explicit_model'",'MODEL ','JAC ','BOXES '))]
        require(replay.returncode==0 and facts(lines)==facts(replay.stdout.decode().splitlines()),'fresh Lean replay')
    return expected
