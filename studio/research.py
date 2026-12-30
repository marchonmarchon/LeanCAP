"""Shared research actions for the local workbench, CLI and reviewer."""
import csv
import hashlib
import io
import json
import math
import re
import tempfile
import zipfile
from pathlib import Path
from fractions import Fraction as Q

from audit170 import expression, require, analyze
from classify import strict
from nonlinear190 import q
from reconcile180 import certificate, replay
from studio.integrate import integrate, shoot

ROOT = Path(__file__).resolve().parents[1]


def encode(x):
    return (json.dumps(x,ensure_ascii=False,indent=2,allow_nan=False)+'\n').encode()


def parse(b):
    return json.loads(b,object_pairs_hook=strict,
                      parse_constant=lambda _: (_ for _ in ()).throw(ValueError('finite JSON only')))


def load_example(key):
    options={'structural':'180/chem-repair','cycle':'200/stuart','flip':'200/flip','circle':'200/circle','section':'200/section',
             'picard':'200/picard','strong':'200/vdp1','vdp':'200/vdp0.5','search':'200/search','gray':'170/gray-scott','chem':'170/chemotaxis',
             'tube':'1110/tube','grid':'1110/nearest','hopf':'1100/focus','repair':'180/gray-band',
             'coupled':'1100/quartic','amplitude':'1110/radial','orbit':'1100/invariant'}
    return parse((ROOT/('examples'+options[key]+'.json')).read_bytes())


def extract(d):
    from investigate1100 import extract as read
    def side(k,root):
        raw=d[k]
        path=root/k
        path.write_text(raw['text'],encoding='utf8')
        spec=dict(file=k,parameters=raw['parameters'],language=raw['language'],
                  locator=raw['locator'])
        if spec['language']=='julia':
            # Scalar Julia subset uses the same operators as the R reader.
            spec['language']='r'
        return read(root,spec,d['states'])
    with tempfile.TemporaryDirectory() as temp:
        parts,locations={},{}
        for key in ('left','right'):
            parts[key],locations[key]=side(key,Path(temp))
    case=dict(schema='leancap.audit/1',doi=d['doi'],states=d['states'],point=d['point'],**parts)
    return case,locations


def field(d):
    import sympy as sp
    states=d['states']
    params=d['parameters']
    keys=states+list(params)
    require(1<=len(states)<=8 and len(params)<=12 and len(set(keys))==len(keys)
            and all(re.fullmatch('[a-zA-Z][a-zA-Z0-9_]{0,30}',k) for k in keys)
            and len(d['rhs'])==len(states),'state names or RHS dimensions')
    names={k:sp.Symbol(k) for k in keys}
    xs=[names[k] for k in states]
    fixed={names[k]:sp.Rational(q(v)) for k,v in params.items()}
    rows=[]
    for line in d['rhs']:
        f=expression(line.replace('^','**'),'python',names).xreplace(fixed)
        p=sp.Poly(f,*xs)
        rows.append([[str(c),*m] for m,c in p.terms() if c] or [['0']+[0]*len(xs)])
    return rows


def reconcile_case(case, bounds=None, tolerance='0'):
    r,_=analyze(case)
    if bounds is None:
        bounds={}
        for k,(u,v) in r['parameter_changes'].items():
            if u is not None and v is not None:
                a,b=sorted([Q(u),Q(v)])
                bounds[k]=[u,str(a),str(b),'1']
    require(bounds,'specify adjustable parameters')
    return dict(schema='leancap.reconcile/1',source=case['doi'],vary=bounds,
                target=dict(audit=case,adjust='left',tolerance=tolerance))


def explore(d):
    rows=field(d)
    initial=list(map(q,d['initial']))
    require(len(initial)==len(rows),'one initial value per state')
    t=q(d['time'])
    n=d.get('steps',500)
    require(0<t<=500 and type(n) is int and 10<=n<=5000,'time or steps outside budget')
    terms=[[(float(Q(c)),k) for c,*k in row] for row in rows]
    def f(z):
        return [sum(c*math.prod(v**i for i,v in zip(k,z) if i) for c,k in row) for row in terms]
    h=float(t/n)
    z=list(map(float,initial))
    out=[]
    def shift(v,w):
        return [a+w*b for a,b in zip(z,v)]
    for i in range(n+1):
        require(all(math.isfinite(v) and abs(v)<1e8 for v in z),'trajectory diverged, reduce time or step')
        out.append([i*h,*z])
        if i<n:
            a=f(z)
            b=f(shift(a,h/2))
            c=f(shift(b,h/2))
            e=f(shift(c,h))
            z=shift([u+2*v+2*w+x for u,v,w,x in zip(a,b,c,e)],h/6)
    return dict(status='numerical RK4',field=rows,path=out)


def sweep(d):
    """Planar equilibrium search by multistart Newton. No completeness claim."""
    from nonlinear190 import poly
    model=d['model']
    k=d['parameter']
    require(k in model['parameters'] and len(model['states'])==2,'select a planar parameter')
    a,b=map(q,d['interval'])
    require(a<b,'increasing scan range required')
    out=[]
    seeds=[]
    for i in range(41):
        v=round(float(a+(b-a)*i/40),8)
        rows=field(dict(model,parameters={**model['parameters'],k:format(v,'.8f')}))
        p,r=[[(float(c),*m) for m,c in poly(row,2).items()] for row in rows]
        def val(P,x,y):
            return (sum(c*x**j*y**l for c,j,l in P),
                    sum(c*j*x**(j-1)*y**l for c,j,l in P if j),
                    sum(c*l*x**j*y**(l-1) for c,j,l in P if l))
        pts=[]
        for x,y in seeds+[(x,y) for x in (-3.,-1.,0.,1.,3.) for y in (-3.,-1.,0.,1.,3.)]:
            for _ in range(25):
                if max(abs(x),abs(y))>1e5:
                    break
                u,m,n=val(p,x,y)
                w,o,s=val(r,x,y)
                det=m*s-n*o
                if max(abs(u),abs(w))<1e-10:
                    if all(math.hypot(x-X,y-Y)>1e-4 for X,Y in pts):
                        pts.append((x,y))
                        kind=('unstable' if det < -1e-8 or m+s>1e-8 else
                              'stable' if det>1e-8 and m+s < -1e-8 else 'critical')
                        out.append([v,x,y,kind,m+s,det])
                    break
                if abs(det)<1e-12:
                    break
                x,y=x-(s*u-n*w)/det,y-(m*w-o*u)/det
        seeds=pts[:25]
    return dict(status='numerical · sampled Newton roots',points=out)


def proofs(d):
    from certify160 import generate
    schema=d['schema']
    if schema=='leancap.audit/1':
        report,models=analyze(d)
        return {k:generate(json.dumps(m))[0] for k,m in models.items()},report
    if schema=='leancap.spectrum/1':
        src,r=generate(json.dumps(d))
    else:
        src,r=certificate(d)
    return {'claim':src},r


def compute(d,check=False):
    schema=d['schema']
    if schema in ('leancap.flow/2','leancap.section/2'):
        r=(integrate if schema=='leancap.flow/2' else shoot)(d)
        return r,{},{}
    if schema=='leancap.model/2':
        return explore(d),{},{}
    if schema=='leancap.sources/2':
        case,loc=extract(d)
        src,r=proofs(case)
        r.update(locations=loc,audit=case)
    else:
        src,r=proofs(d)
    logs={k:replay(v) for k,v in src.items()} if check else {}
    if schema in ('leancap.audit/1','leancap.sources/2'):
        r['scope']='individual spectra at the entered point. Comparison and source transcription are outside Lean'
    r['status']=('conditional Lean replay' if r.get('conditional') else 'Lean replay') if logs else 'unverified proposal'
    return r,src,logs


def package(d,check):
    r,src,logs=compute(d,check)
    raw=encode(d)
    sha=lambda b: hashlib.sha256(b).hexdigest()
    files={'input.json':raw,'report.json':encode(r)}
    for k,v in src.items():
        files[k+'.lean']=v.encode()
    for k,v in logs.items():
        files[k+'.log']=v.encode()
    files['methods.tex']=(r'\paragraph{Computational methods} LeanCAP 2.0 development build. '
        +r'Input SHA-256 \texttt{'+sha(raw)+'}. Evidence level: '+r['status']+
        '. See report.json for scope and assumptions.\n').encode()
    files['README.txt']=b'Open this ZIP in LeanCAP Studio Review or run leancap review FILE.zip. Only regenerated local proofs are executed. Inspect the input and theorem statements independently.\n'
    if 'path' in r:
        out=io.StringIO()
        w=csv.writer(out)
        for row in r['path']:
            w.writerow([row['t'],*sum(row['box'],[])] if isinstance(row,dict) else row)
        files['trajectory.csv']=out.getvalue().encode()
    files['SHA256SUMS']=''.join(sha(v)+'  '+k+'\n' for k,v in sorted(files.items())).encode()
    b=io.BytesIO()
    with zipfile.ZipFile(b,'w',zipfile.ZIP_DEFLATED) as z:
        for k,v in files.items():
            z.writestr(k,v)
    return b.getvalue(),r


def review(data):
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        require(len(z.infolist())<=24 and len(set(z.namelist()))==len(z.namelist()) and
                sum(i.file_size for i in z.infolist())<=12_000_000,'unsafe archive size or duplicates')
        files={k:z.read(k) for k in z.namelist()}
    manifest=files.pop('SHA256SUMS')
    require(manifest==''.join(hashlib.sha256(v).hexdigest()+'  '+k+'\n'
            for k,v in sorted(files.items())).encode(),'checksum mismatch')
    d=parse(files['input.json'])
    report=parse(files['report.json'])
    # Recompute the proposal independently of any incoming assertion or Lean file.
    expected,r=package(d,False)
    with zipfile.ZipFile(io.BytesIO(expected)) as z:
        fixed=set(z.namelist())-{'SHA256SUMS','methods.tex','report.json'}
        require(all(files.get(k)==z.read(k) for k in fixed),'regenerated evidence differs')
    old=report.get('status')
    claim=r['status']=='unverified proposal'
    require(old==r['status'] or (claim and old==('conditional Lean replay' if r.get('conditional')
            else 'Lean replay')),'invalid prior status')
    allowed=fixed|{'report.json','methods.tex'}
    if claim and old!='unverified proposal':
        allowed.update(k[:-5]+'.log' for k in fixed if k.endswith('.lean'))
    require(set(files)==allowed and files['report.json']==encode(dict(r,status=old)),
            'report differs from regenerated result')
    fresh,_,logs=compute(d,True)
    return dict(report=fresh,input=d,checks=list(logs),previous=old,
                scope='Regenerated from input. Logs and prose have no authority. Authorship is unverified.')
