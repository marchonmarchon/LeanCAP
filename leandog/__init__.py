"""RC1. Only literal Core files can request mathematical certificates."""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile
from .evidence import unique,inspect_result
from .review import decode,compare_model,acknowledge
__version__='3.0.0rc1'
HERE=Path(__file__).resolve().parent
ROOT=HERE if (HERE/'Core').is_dir() else HERE.parent
SPEC='36bda88d74c3adde73798312d41bcb711e6d6f160379c8d0a105c6e0642a71ea'

MATRIX_SPEC='5240355a5b63c9a61d47756c085a7363b1e5d49c795962bb071896271d163bde'

TRI_SPEC='fa0b98c071a2869ffc7ac9aecbf7d4a4f08d0001215cb4d76f825f89888aa91a'

LYAP_SPEC='dc7fed3aba69e0dabcf9e4f02821b8105d5858faa7613c269f889435dff06969'

GROWTH_SPEC='f9e7d665832d081c0c8d884a130c38eccdb005682203b39d564a33c020f4c7c3'

NEUTRAL_SPEC='e68d51875a32035e07b931ca9e5414cdfd57ae1bed61893abd9fa58f26c97fc3'
POLY_SPEC='1b5409578d7db1255c2326775ca158ae1986d814e8fe78bd22131c621b404978'

RATIONAL_SPEC='931a88145e558dca7405540d5a03b09642b959ef24b502c90b96a74fb25698a2'
ENCLOSURE_SPEC='7e8ab8f9c1f5929aa0e42850b017e2eb43f3471eac834d25a080d74b7769d2b1'
ISOLATION_SPEC='68eee826e330c18a8058a80ed59f5fc5e6a8b603af0e3ea6857cbfd8bb097362'

def _invoke(script,args):
    proc=subprocess.run([sys.executable,'-I','-B','-X','utf8',str(script),*args],
        cwd=ROOT,capture_output=True,timeout=350)
    if proc.returncode:
        message=proc.stderr.decode('utf-8','replace').strip()
        raise ValueError(message or 'No result. Check toolchain, input and requested claim.')
    return json.loads(proc.stdout,object_pairs_hook=unique)

def _digest(b):return hashlib.sha256(b).hexdigest()

def verify_model(model,label,dest):
    """Require original .ld bytes. Never read an old receipt as authority."""
    if type(model) is not bytes or type(label) is not str or label not in (('enclosed','isolated') if model.startswith(b'I ') else ('stable','neutral','growing')):
        raise TypeError('Supply exact model bytes and a matching claim.')
    decode(model)
    matrix=model.startswith(b'M ')
    tri=matrix and model.count(b';')>=3
    pinned=TRI_SPEC if tri else MATRIX_SPEC if matrix else SPEC
    expected='triangular-matrix-spectrum' if tri else 'exact-matrix-spectrum' if matrix else 'planar-polynomial-spectrum'
    if tri and model.count(b';') < 10:
        rows=[line.split() for line in model[4:].split(b';')]
        n=len(rows)
        if all(len(r)==2*n for r in rows):
            sides={j>i for i,r in enumerate(rows) for j in range(n) if i!=j and int(r[2*j])}
            if len(sides)==2:
                if label=='neutral':pinned,expected=NEUTRAL_SPEC,'exact-matrix-neutral'
                elif label=='growing':pinned,expected=GROWTH_SPEC,'exact-matrix-growth'
                else:pinned,expected=LYAP_SPEC,'lyapunov-matrix-stability'
    if model.startswith(b'P '):pinned,expected=POLY_SPEC,'polynomial-linearization'
    elif model.startswith(b'R '):pinned,expected=RATIONAL_SPEC,'rational-linearization'
    elif model.startswith(b'I '):
        pinned,expected=(ENCLOSURE_SPEC,'interval-enclosure') if label=='enclosed' else (ISOLATION_SPEC,'root-isolation')
    elif not tri and len(model)>1024:raise ValueError('Model exceeds the Core transport limit')
    folder=Path(dest).resolve()
    if folder.exists():raise FileExistsError('Use a fresh evidence directory')
    folder.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder.parent) as d:
        src=Path(d)/'input.ld'
        src.write_bytes(model)
        stage=Path(d)/'evidence'
        rec=_invoke(HERE/'proof_worker.py',[str(src),label,str(stage)])
        checked=inspect_result(ROOT/'Core',stage,rec,model,label,pinned,expected,__version__)
        if folder.exists():raise FileExistsError('Use a fresh directory')
        stage.rename(folder)
    return checked

from .intake import inspect_source,capture

def worksheet(data,language,states,*,context=None):
    if context is not None:
        try:return capture(data,language,states,context)
        except (SyntaxError,RecursionError,ArithmeticError,KeyError,IndexError,TypeError) as e:
            raise ValueError('Unsupported source or context. '+str(e)) from e
    if type(data) is not bytes or type(language) is not str or type(states) not in (list,tuple) or not all(type(s) is str for s in states):
        raise TypeError('Supply source bytes, language and state names.')
    with tempfile.TemporaryDirectory() as d:
        src=Path(d)/'source'
        src.write_bytes(data)
        rec=_invoke(HERE/'worksheet_worker.py',[language,str(src),*states])
    if rec['source_sha256']!=_digest(data) or rec['review']!='required' or rec['source_text'].encode()!=data:
        raise ValueError('Worksheet mismatch')
    return record(rec)

def certify_stability(system,variables,equilibrium,*,parameters=None,diffusion=None,q=()):
    """Migration guard on the historical automatic adapter."""
    raise ValueError('Automatic SymPy certification retired. Use sympy_worksheet for review, then verify_model on independently entered bytes.')

def analyze(model,claims=()):
    raise ValueError('Legacy studies cannot receive Core certificates. Use Beta 8 for historical reproduction only.')

from .record import record, read, sympy_record

def sympy_worksheet(system,variables,equilibrium,*,parameters=None):
    return sympy_record(system,variables,equilibrium,parameters)

def load_ipython_extension(ip):
    def show(line):
        obj=ip.user_ns.get(line.strip())
        data=read(obj)
        if data.get('schema')!='leandog.untrusted-proposal/2':
            raise ValueError('Use the current captured worksheet')
        return 'Unverified worksheet snapshot '+obj.captured+' — recapture after edits.\n'+json.dumps(data,indent=2)
    ip.register_magic_function(show,'line','leandog')


def bind_parameters(context,raw):
    """Snapshot explicit UTF-8 JSON parameter bytes. No paths read by the parser."""
    if type(context)!=dict or type(raw)!=bytes or len(raw)>16384:
        raise ValueError('Choose a profile and supply up to 16 KiB of parameter JSON')
    if {'parameter_json','parameter_sha256'} & context.keys():
        raise ValueError('Duplicate parameter source')
    return dict(context,parameter_json=raw.decode('utf8'),parameter_sha256=hashlib.sha256(raw).hexdigest())
