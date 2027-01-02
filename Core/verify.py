"""Thin transport only. Lean parses the complete model literal and proves the claim."""
import os,hashlib,json,re,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent

def triangular(data):
    return data.startswith(b'M ') and data.count(b';')>=3

def encode(raw,label):
    """Emit only character literals and indexed row proofs. Lean checks every hint."""
    if not raw.startswith('M : '):
        raise ValueError('Expected M : and complete rows')
    rows=[r.split(' ') for r in raw[4:].split(' ; ')]
    n=len(rows)
    if not all(len(r)==2*n and all(re.fullmatch(r'-?[0-9]{1,10}',x) for x in r) for r in rows):
        raise ValueError('Expected one square matrix of rational pairs')
    if any(x.startswith('-') or int(x)==0 for r in rows for x in r[1::2]):
        raise ValueError('Positive denominators required')
    left=any(int(r[2*j]) for i,r in enumerate(rows) for j in range(i))
    lyap=4<=n<=10 and left and any(int(r[2*j]) for i,r in enumerate(rows) for j in range(i+1,n))
    index=next((i for i,r in enumerate(rows) if (label=='neutral' and int(r[2*i])==0) or (label=='growing' and int(r[2*i])>0)),0)
    ls=['open Trusted.Batch','set_option maxRecDepth 4096','set_option maxHeartbeats 8000000',f'def plan : Plan := ⟨{n},{str(not left).lower()},.{label},{index}⟩']
    if lyap:ls.pop()
    words={}
    for i,r in enumerate(rows):
        for x in r:
            if x not in words:
                words[x]='w'+str(len(words))
                ls.append('def '+words[x]+' : Word := ['+','.join(map(repr,x))+']')
        pairs=[f'({words[a]},{words[b]})' for a,b in zip(r[::2],r[1::2])]
        ls+= [f'def r{i} : Line := ['+','.join(pairs)+']']
        if not lyap:ls+= [f'theorem h{i} : rowCheck plan {i} r{i} = true := by decide +kernel']
    ls+=['def inputTable : Table := ['+','.join(f'r{i}' for i in range(n))+']']
    if lyap:
        sys.path.insert(0,str(HERE))
        if label=="growing":from growth_hint import emit
        elif label=="neutral":from neutral_hint import emit
        else:from lyap_hint import emit
        return emit(rows,label,ls)
    ls+=[f'theorem explicit_model : Trusted.Tri.Certified (render inputTable) .{label} := by',
         '  exact sound plan inputTable (by decide +kernel) ('+' '.join(f'Checked.cons h{i} (' for i in range(n))+'Checked.nil'+')'*(n+1),
         '#print axioms explicit_model','#eval IO.println ("MODEL " ++ render inputTable)']
    return '\n'.join(ls)+'\n'

def statement(data,label):
    if type(data) is not bytes or type(label) is not str:raise ValueError("literal bytes and label required")
    if data.startswith(b'I '):
        sys.path.insert(0,str(HERE))
        import box_hint
        raw=data.decode('ascii')
        return raw,'\n'+box_hint.propose(raw,label)[0]
    if label not in ('stable','growing','neutral'):raise ValueError('unknown claim')
    if data.startswith((b'P ',b'R ')):
        sys.path.insert(0,str(HERE))
        import poly_hint
        raw=data.decode('ascii')
        return raw,'\n'+poly_hint.emit(raw,label)
    tri=triangular(data)
    if not data or (not tri and len(data)>1024):raise ValueError('model length')
    raw=data.decode('ascii')
    words=raw.split(' ')
    if (not tri and len(words)>128) or not all(re.fullmatch(r'(?:M|x|y|c|:|;|\*|\+|-?[0-9]{1,10})',w) for w in words):
        raise ValueError('expected canonical ASCII tokens with single spaces and no newline')
    matrix=raw.startswith('M ')
    prop,lemma=('Trusted.Exact.CertifiedMatrix','Trusted.Exact.sound') if matrix else ('Trusted.Certified','Trusted.sound')
    if tri:
        return raw, '\n'+encode(raw,label)
    limits='set_option maxHeartbeats 4000000'
    return raw, f'\n{limits}\ntheorem explicit_model : {prop} "{raw}" .{label} := by\n  apply {lemma}\n  decide +kernel\n#print axioms explicit_model\n'

def check_claim(data,label,end):
    """Check for drift in the generated statement independently of witness search."""
    extra=''
    if data.startswith((b'P ',b'R ')):
        target='Trusted.Poly.Certified (Trusted.Poly.renderWords polyWords)'
        if data.startswith(b'R '): target=target.replace('Trusted.Poly.','Trusted.RatField.')
        extra=' jac'
        lyap=True
    elif data.startswith(b'I '):
        n=int(data.split()[1])
        target=(f'Trusted.Enclosure.Enclosed {n} (Trusted.RatField.renderWords boxWords) answer' if label=='enclosed'
                else 'Trusted.Enclosure.Isolated (Trusted.RatField.renderWords boxWords) answers')
        if [v for v in end.splitlines() if v.startswith('theorem explicit_model')]!=[f'theorem explicit_model : {target} := by']:
            raise ValueError('Wrong enclosure theorem')
        return True
    elif triangular(data):
        rows=[line.split() for line in data[4:].split(b';')]
        n=len(rows)
        lower=any(int(r[2*j]) for i,r in enumerate(rows) for j in range(i))
        upper=any(int(r[2*j]) for i,r in enumerate(rows) for j in range(i+1,n))
        lyap=4<=n<=10 and lower and upper
        if lyap and label not in ('stable','growing','neutral'):
            raise ValueError('Unsupported dense matrix label')
        dense='Trusted.Neutral' if label=='neutral' else 'Trusted.Growth' if label=='growing' else 'Trusted.Lyap'
        target=(dense if lyap else 'Trusted.Tri')+'.Certified (render inputTable)'
    else:
        prop='Trusted.Exact.CertifiedMatrix' if data.startswith(b'M ') else 'Trusted.Certified'
        target=prop+' "'+data.decode('ascii')+'"'
        lyap=False
    declarations=[s for s in end.splitlines() if s.startswith('theorem explicit_model')]
    if declarations!=[f'theorem explicit_model : {target} .{label}{extra} := by']:
        raise ValueError('Generated claim does not match the requested theorem')
    return lyap


def verify(data,label,dest):
    raw,end=statement(data,label)
    use_lyap=check_claim(data,label,end)
    base=(HERE/'Trusted.lean').read_bytes()
    if hashlib.sha256(base).hexdigest()!='36bda88d74c3adde73798312d41bcb711e6d6f160379c8d0a105c6e0642a71ea':
        raise ValueError('Core differs from the admitted specification')
    capability='planar-polynomial-spectrum'
    scope='Equilibrium and linearization of this explicit planar polynomial only'
    box=data.startswith(b'I ')
    poly=data.startswith((b'P ',b'R ',b'I '))
    if triangular(data) or poly:
        extension=(HERE/'Triangular.lean').read_bytes()
        if hashlib.sha256(extension).hexdigest()!='39ba3d262b2e543a4c19bde7f095c18e816e245caf2c4f3269d4a79c0a8c73ed':
            raise ValueError('Unapproved triangular specification')
        _,extra,body=extension.split(b'\n',2)
        base=extra+b'\n'+base+b'\n'+body
        batch=(HERE/'Batch.lean').read_bytes()
        if hashlib.sha256(batch).hexdigest()!='324d6d6a05f9a9b6422904d21dc8d4a43552ff263960eb0dceb8603009211ebe':
            raise ValueError('Unapproved row proof specification')
        base+=b'\n'+batch.split(b'\n',1)[1]
        if hashlib.sha256(base).hexdigest()!='fa0b98c071a2869ffc7ac9aecbf7d4a4f08d0001215cb4d76f825f89888aa91a':
            raise ValueError('Unexpected proof prefix')
        capability='triangular-matrix-spectrum'
        scope='Continuous-time spectrum of this exact triangular matrix only'
        if use_lyap:
            lyap=(HERE/'Lyapunov.lean').read_bytes()
            if hashlib.sha256(lyap).hexdigest()!='09facdcbede69284c242843b8e7a095dd160b5e8532f68149ae3539e79e7c0cc' or (not box and label not in ('stable','growing','neutral')):
                raise ValueError('Unapproved Lyapunov proof')
            _,imp,body=lyap.split(b'\n',2)
            base=imp+b'\n'+base+b'\n'+body
            if hashlib.sha256(base).hexdigest()!='dc7fed3aba69e0dabcf9e4f02821b8105d5858faa7613c269f889435dff06969':
                raise ValueError('Unexpected Lyapunov prefix')
            capability='lyapunov-matrix-stability'
            scope='Strict continuous-time spectral stability of this exact matrix only'
            if label in ('growing','neutral') or poly:
                growth=(HERE/'Growth.lean').read_bytes()
                if hashlib.sha256(growth).hexdigest()!='42c8266c2c4bb690ce2b9f590cf20184b990c3450d6b85d20cece0bec4a44b50':
                    raise ValueError('Unapproved growth proof')
                base+=b'\n'+growth.split(b'\n',1)[1]
                if hashlib.sha256(base).hexdigest()!='f9e7d665832d081c0c8d884a130c38eccdb005682203b39d564a33c020f4c7c3':
                    raise ValueError('Unexpected growth prefix')
                capability='exact-matrix-growth'
                scope='A characteristic root of this exact continuous-time matrix has strictly positive real part'
                if label=='neutral' or poly:
                    for filename,pin in [('Neutral','e68d51875a32035e07b931ca9e5414cdfd57ae1bed61893abd9fa58f26c97fc3'),('Polynomial','1b5409578d7db1255c2326775ca158ae1986d814e8fe78bd22131c621b404978')]:
                        ext=(HERE/(filename+'.lean')).read_bytes()
                        base+=b'\n'+ext.split(b'\n',1)[1]
                        if hashlib.sha256(base).hexdigest()!=pin:raise ValueError('Unexpected '+filename+' prefix')
                        if not poly:break
                    capability='polynomial-linearization' if poly else 'exact-matrix-neutral'
                    scope=('Exact equilibrium and Jacobian spectrum of this literal polynomial system only' if poly
                           else 'Nonpositive real parts with an imaginary-axis root. Polynomial growth remains possible')
    elif raw.startswith('M '):
        extension=(HERE/'MatrixCore.lean').read_bytes()
        if hashlib.sha256(extension).hexdigest()!='d3da035acf370d96e4f42c453570b00b5274719cc092493fb871b72f3fe3de4b':
            raise ValueError('Unapproved matrix specification')
        base+=b'\n'+extension.split(b'\n',1)[1]
        capability='exact-matrix-spectrum'
        scope='Continuous-time spectrum of this literal matrix only'
    if box or raw.startswith('R '):
        for name,pin in [('Rational', '931a88145e558dca7405540d5a03b09642b959ef24b502c90b96a74fb25698a2'), ('Enclosure', '7e8ab8f9c1f5929aa0e42850b017e2eb43f3471eac834d25a080d74b7769d2b1'), ('Isolation', '68eee826e330c18a8058a80ed59f5fc5e6a8b603af0e3ea6857cbfd8bb097362')]:
            ext=(HERE/(name+'.lean')).read_bytes()
            if name=='Rational':
                _,imp,body=ext.split(b'\n',2)
                base=imp+b'\n'+base+b'\n'+body
            else: base+=b'\n'+ext.split(b'\n',1)[1]
            if hashlib.sha256(base).hexdigest()!=pin: raise ValueError('Unexpected '+name+' prefix')
            if not box or (name=='Enclosure' and label=='enclosed'): break
        if not box:
            capability='rational-linearization'
            scope='Original domain near this equilibrium and continuous-time Jacobian spectrum only'
        elif label=='enclosed':
            capability='interval-enclosure'
            scope='Defined throughout the supplied closed box and bounded by the reported interval'
        else:
            capability='root-isolation'
            scope='Defined on the supplied closed interval with exactly one distinct root per bracket and no others there'
    proof=base+end.encode()
    version=subprocess.check_output(['lean','--version'],text=True,cwd=HERE).strip()
    if not version.startswith('Lean (version 4.28.0,'):raise RuntimeError('use Lean 4.28.0')
    dest.mkdir(exist_ok=False)
    (dest/'model.ld').write_bytes(data)
    (dest/'Certificate.lean').write_bytes(proof)
    with tempfile.TemporaryDirectory() as td:
        Path(td,'Certificate.lean').write_bytes(proof)
        # Work from project root so elan uses the pinned toolchain. Only mathlib is imported.
        cmd=['lean'] if os.getenv('LEAN_PATH') or not (HERE/'.lake').is_dir() else ['lake','env','lean']
        r=subprocess.run(cmd+['-j2','-s65536',str(Path(td,'Certificate.lean'))],cwd=HERE,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=300)
    (dest/'compiler.log').write_bytes(r.stdout)
    output=r.stdout.decode('utf8',errors='replace')
    axioms=re.findall(r"^'explicit_model' depends on axioms: \[([^\]]*)\]",output,re.M)
    if r.returncode or len(axioms)!=1 or not set(axioms[0].split(', '))<={'propext','Classical.choice','Quot.sound'}:
        raise ValueError('No certificate. Inspect compiler.log. Failure does not prove the opposite.')
    if triangular(data) or poly:
        # The theorem argument is the canonical rendering of its explicit table.
        # Compare its Lean serialization against the original bytes, never a normalized copy.
        if [ln for ln in r.stdout.splitlines() if ln.startswith(b'MODEL ')] != [b'MODEL '+data]:
            raise ValueError('Input and Lean rendering disagree. No certificate.')
    if box:
        from box_hint import propose,rendered
        out=propose(raw,label)[1]
        if [s for s in output.splitlines() if s.startswith('BOXES ')]!=[rendered(out)]:
            raise ValueError('Box printout mismatch')
    elif poly:
        from poly_hint import linearize
        J=linearize(raw)
        matrix='M : '+' ; '.join(' '.join(f'{x.numerator} {x.denominator}' for x in row) for row in J)
        if [s for s in output.splitlines() if s.startswith('JAC ')]!=['JAC '+matrix[4:]]:
            raise ValueError('Jacobian printout mismatch')
    if (dest/'model.ld').read_bytes()!=data or (dest/'Certificate.lean').read_bytes()!=proof:
        raise ValueError("Evidence changed during verification")
    receipt=dict(version="3.0.0rc1",capability=capability,scope=scope,model=raw,label=label,
        model_sha256=hashlib.sha256(data).hexdigest(),proof_sha256=hashlib.sha256(proof).hexdigest(),
        core_sha256=hashlib.sha256(base).hexdigest(),lean=version,axioms=axioms[0],
        translation_verified=False,runtime_verified=False,paper_verified=False)
    if box:receipt['bounds' if label=='enclosed' else 'brackets']=out
    elif poly:receipt['jacobian']=matrix
    (dest/'model-receipt.json').write_text(json.dumps(receipt,indent=2))
    print(json.dumps(receipt))
if __name__=='__main__':
    try:
        _,file,label,folder=sys.argv
        sys.path.insert(0,str(HERE.parent if (HERE.parent/'leandog').is_dir() else HERE.parent.parent))
        from leandog import verify_model
        print(json.dumps(verify_model(Path(file).read_bytes(),label,folder)))
    except Exception as e:
        print('Unverified:',e,file=sys.stderr)
        sys.exit(1)
