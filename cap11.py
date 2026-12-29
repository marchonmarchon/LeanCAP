"""Adaptive rotating pseudo-arclength charts with Lean-checked overlap witnesses."""
import argparse, json, sys, tempfile, subprocess, os
from pathlib import Path
from cap10 import (ROOT,D,I,Jet,require,parse,digest,evaluate,number,vec,code,load,
                   discover,render,validate)

VERSION='leancap.atlas/1'


def graph(rows,names,a):
    terms = [['*',w,x] for w,x in zip(a['normal'],names) if w]
    e = terms[0]
    for term in terms[1:]:
        e = ['+',e,term]
    return [x for x,d in rows]+[e]


def box(a):
    return [I(x-a['radius'],x+a['radius']) for x in a['center']]


def inside(a,X):
    v = sum((I(w*D)*t for w,t in zip(a['normal'],X)),I(0))
    return (a['lo']<v.l and v.h<a['hi'] and
            all(t.l<=s.l<=s.h<=t.h for t,s in zip(box(a),X)))


def check_chart(rows,names,a):
    m = len(names)
    require(type(a) is dict and set(a)=={'normal','center','inverse','radius','lo','hi'},'chart schema')
    B = a['inverse']
    require(type(B) is list and len(B)==m and all(type(v) is list and len(v)==m
            and all(type(t) is int for t in v) for v in [a['center'],a['normal']]+B),'chart dimension')
    require(all(type(a[k]) is int for k in ('lo','hi','radius')) and
            a['lo']<a['hi'] and a['radius']>0 and any(a['normal']),'invalid section interval')
    G = graph(rows,names,a)
    env = dict(zip(names,map(I,a['center'])))
    env[None] = lambda x:I(x*D)
    f = [evaluate(e,env,I.exp) for e in G]
    f[-1] = f[-1]+I(-a['hi'],-a['lo'])
    J = []
    for j in range(m):
        env = {x:Jet(t,I(D if i==j else 0)) for i,(x,t) in enumerate(zip(names,box(a)))}
        env[None] = lambda x:Jet(I(x*D))
        J.append([evaluate(e,env,Jet.exp).b for e in G])
    def dot(row,v):
        return sum((I(-b)*x for b,x in zip(row,v)),I(0))
    for i,row in enumerate(B):
        require(4*dot(row,f).mag()<=a['radius'],'chart residual')
        require(2*sum((I(D if i==j else 0)+dot(row,col)).mag() for j,col in enumerate(J))<=D,
                'chart defect')


def check(c):
    require(type(c) is dict and set(c)=={'schema','model','sha256','charts','seams','folds',
            'requested','stop','unresolved'} and c['schema']==VERSION,'atlas schema')
    names,rows,_ = parse(c['model'])
    require(c['sha256']==digest(c['model']),'model fingerprint')
    L,S = c['charts'],c['seams']
    require(all(type(c[k]) is list for k in ('charts','seams','folds','unresolved')) and
            type(c['requested']) is int and 0<len(L)<=c['requested'] and len(S)+1==len(L),'chain length')
    require((c['stop'] is None)==(len(L)==c['requested']),'incorrect completion status')
    if c['stop'] is not None:
        stop = c['stop']
        require(type(stop) is dict and set(stop)=={'index','reason'} and
                type(stop['index']) is int and stop['index']==len(L) and
                type(stop['reason']) is str and stop['reason'].strip(),'invalid stop diagnostics')
    u = c['unresolved']
    labels = [v for v in u if type(v) is str]
    gaps = [v for v in u if type(v) is int]
    require(labels in ([],['lo'],['hi'],['lo','hi']) and gaps==sorted(set(gaps)) and
            all(0<=v<len(L)+1-len(labels) for v in gaps) and u==labels+gaps and
            len(u)==len(labels)+len(gaps) and all(type(v) in (str,int) for v in u),
            'invalid unresolved diagnostics')
    for a in L+S:
        check_chart(rows,names,a)
    for i,s in enumerate(S):
        require(inside(L[i],box(s)) and inside(L[i+1],box(s)),f'gap after chart {i}')
        require(sum(x*y for x,y in zip(L[i]['normal'],L[i+1]['normal']))>0,'orientation')
    seen=[]
    for entry in c['folds']:
        require(type(entry) is dict and set(entry)=={'chart','certificate'},'fold record')
        j,d = entry['chart'],entry['certificate']
        require(type(j) is int and 0<=j<len(L),'fold chart index')
        validate(d)
        require(d['sha256']==c['sha256'],'wrong fold model')
        X = box(d)[:len(rows)]+[box(d)[-1]]
        require(inside(L[j],X),'fold outside chart')
        require(all(any(x.h<y.l or y.h<x.l for x,y in zip(X,Y)) for Y in seen),'duplicate fold box')
        seen.append(X)


def trace(model,count,step,direction,retries=19):
    import sympy as sp
    from mpmath import mp
    mp.dps=90
    names,rows,seed=parse(model)
    require(0<=retries<=100 and count>=1 and direction in (-1,1),'invalid retries (0 to 100), chart count or orientation')
    m=len(names)
    xs=sp.symbols(f'a0:{m}')
    env=dict(zip(names,xs))
    env[None]=sp.Integer
    F=sp.Matrix([evaluate(e,env,sp.exp) for e,d in rows])
    f=sp.lambdify(xs,F,'mpmath')
    df=sp.lambdify(xs,F.jacobian(xs),'mpmath')
    def exact(t):
        return mp.mpf(t.numerator)/t.denominator
    def tangent(x,ref):
        A=df(*x)
        # Signed maximal minors span the kernel of the rectangular derivative.
        u=mp.matrix([(-1)**j*mp.det(mp.matrix([[A[i,k] for k in range(m) if k!=j]
                     for i in range(m-1)])) for j in range(m)])
        require(mp.norm(u)>0,'rank deficient seed')
        u/=mp.norm(u)
        if ref is None:
            j=max(range(m-1),key=lambda i:abs(u[i]))
            if abs(u[j])<mp.mpf("1e-30"):
                j=m-1
            return u if direction*u[j]>0 else -u
        return u if mp.fdot(u,ref)>0 else -u

    def normal(t):
        return [int(mp.nint(v*1024)) for v in t]

    def border(x,w):
        return mp.matrix(df(*x).tolist()+[w])

    def correct(x,w,s):
        for _ in range(16):
            b=mp.matrix(list(f(*x))+[mp.fdot(x,w)-s])
            if mp.norm(b,mp.inf)<mp.mpf('1e-73'):
                return x
            x=x-mp.lu_solve(border(x,w),b)
        raise ValueError('corrector stalled')

    def quant(t):
        return int(mp.nint(t*D))

    def piece(x,t,h):
        w=normal(t)
        u=mp.fdot(x,w)
        width=h*mp.fdot(t,w)*mp.mpf('0.64')
        inv=border(x,w)**-1
        a=dict(center=list(map(quant,x)),inverse=[list(map(quant,b)) for b in inv.tolist()],
               normal=w,radius=quant(3*h),lo=quant(u-width),hi=quant(u+width))
        check_chart(rows,names,a)
        return a

    x=mp.matrix(list(map(exact,seed)))
    w=normal(tangent(x,None))
    x=correct(x,w,mp.fdot(x,w))
    t=tangent(x,None)
    limit=exact(number(step))
    require(limit>0,'positive step needed')
    h=limit
    c=dict(schema=VERSION,model=model,sha256=digest(model),charts=[],seams=[],folds=[],
           requested=count,stop=None,unresolved=[])
    L,S=c['charts'],c['seams']
    samples=[]
    for i in range(count):
        for attempt in range(retries+1):
            try:
                w=normal(t)
                y=correct(x+h*t,w,mp.fdot(x+h*t,w)) if i else x
                v=tangent(y,t)
                a=piece(y,v,h)
                if i:
                    require(sum(p*q for p,q in zip(L[-1]['normal'],a['normal']))>0,'normal reversal')
                    mid=(y+x)/2
                    b=correct(mid,w,mp.fdot(mid,w))
                    bridge=piece(b,tangent(b,t),min(h/256,mp.mpf(2)**-40))
                    require(inside(L[-1],box(bridge)) and inside(a,box(bridge)),'unverified overlap')
                    S.append(bridge)
                L.append(a)
                x,t=y,v
                samples.append((x,t))
                h=min(limit,h*mp.mpf('1.125'))
                break
            except (ValueError,ZeroDivisionError,OverflowError) as exc:
                reason=str(exc) or 'singular step'
                h/=2
        else:
            require(L,'no validated chart: '+reason)
            c['stop']=dict(index=i,reason=reason)
            break

    # Check both outer endpoints as well as consecutive corrected centers.
    for idx,key in [(0,'lo'),(-1,'hi')]:
        z,v=samples[idx]
        try:
            q=correct(z,L[idx]['normal'],mp.mpf(L[idx][key])/D)
            samples.insert(0 if idx==0 else len(samples),(q,tangent(q,v)))
        except (ValueError,ZeroDivisionError,OverflowError):
            c['unresolved'].append(key)
    for i,((x,t),(y,v)) in enumerate(zip(samples,samples[1:])):
        if t[m-1]*v[m-1]>0:
            continue
        try:
            d=discover(dict(model,seed=[mp.nstr(a,65,min_fixed=-100,max_fixed=100) for a in (x+y)/2]))
            d.update(model=model,sha256=c['sha256'])
            X=box(d)[:m-1]+[box(d)[-1]]
            j=next(j for j,a in enumerate(L) if inside(a,X))
            if not any(d['center']==r['certificate']['center'] for r in c['folds']):
                c['folds'].append(dict(chart=j,certificate=d))
        except (ValueError,ZeroDivisionError,StopIteration,OverflowError) as exc:
            c['unresolved'].append(i)
    from counting import supplement
    supplement(c,box,inside)
    check(c)
    return c


# Reconstruct proposed Lean cells exactly. Lean rechecks every entry.
class Cell(I):
    def __add__(a,b):
        return Cell(a.l+b.l,a.h+b.h)

    def __mul__(a,b):
        ps=(a.l*b.l,a.h*b.l,a.l*b.h,a.h*b.h)
        return Cell(min(ps)//D,max(ps)//D+1)

    def exp(x):
        require(x.mag()<=2*D,'fixed exp domain')
        t=Cell(D+x.l//(1<<128),D+x.h//(1<<128)+9)
        for _ in range(128):
            t=t*t
        return t

    def __str__(x):
        return f'⟨{x.l},{x.h}⟩'


def cell(e,env,j=None):
    if type(e) is int:
        return Cell(e*D),Cell(0),False
    if type(e) is str:
        return env[e],Cell(D if e==j else 0),e==j
    a,b,h=cell(e[1],env,j)
    if e[0]=='exp':
        u=a.exp()
        return u,u*b,h
    c,d,k=cell(e[2],env,j)
    if e[0]=='+':
        return a+c,b+d,h or k
    return a*c,a*d+c*b,h or k


def table(rows,names,a):
    G=graph(rows,names,a)
    env=dict(zip(names,map(Cell,a['center'])))
    X={x:Cell(t.l,t.h) for x,t in zip(names,box(a))}
    v=[cell(e,env)[0] for e in G]
    def slope(e,j):
        _,b,h=cell(e,X,j)
        return b if h else Cell(0)
    return vec(v),vec(vec(slope(e,j) for j in names) for e in G)


def data(a):
    return '⟨'+vec(a['center'])+','+vec(map(vec,a['inverse']))+','+str(a['radius'])+'⟩'


def emit(c,fast=True,bench=False):
    check(c)
    m=c['model']
    names,rows,_=parse(m)
    n=len(rows)
    l=len(c['charts'])
    ns='LeanCAP.Run.R'+digest(c)
    # Share the original model, rational translation and zero equivalence with v0.10.
    proto=render(dict(model=m,pivot=0,center=[],inverse=[],radius=1))
    header=proto[proto.index('open LeanCAP'):proto.index('def witness')]
    out=['import LeanCAP.Atlas',f'namespace {ns}',header,
         'open LeanCAP.Atlas LeanCAP.PAL LeanCAP.Fixed Set']
    put=out.append
    for prefix,charts in [('p',c['charts']),('s',c['seams'])]:
        for i,a in enumerate(charts):
            x=prefix+str(i)
            phase=code(graph(rows,names,a)[-1],names)
            put(f'def {x} : Chart {n} := ⟨{phase},⟨{data(a)},{a["lo"]},{a["hi"]}⟩⟩')
            if fast:
                v,J=table(rows,names,a)
                put(f'def r{x} : Fin {n+1} → Box := {v}')
                put(f'def j{x} : Fin {n+1} → Fin {n+1} → Box := {J}')
                put(f'theorem ok{x} : good model {x} = true :=\n  cachedTest (G := graph model {x}) (C := {x}.p) (r := r{x}) (J := j{x}) (by decide +kernel) (by decide +kernel)')
            else:
                put(f'theorem ok{x} : good model {x} = true := by decide +kernel')
    if bench:
        return '\n'.join(out+[f'end {ns}',''])
    for i in range(l-1):
        put(f'theorem join{i} : (arc model p{i} ∩ arc model p{i+1}).Nonempty :=\n  seam oks{i} (by decide +kernel) (by decide +kernel)')
    put('def pieces := ['+', '.join(f'p{i}' for i in range(l))+']')
    proof='LeanCAP.Atlas.first okp'+str(l-1)
    for i in reversed(range(l-1)):
        proof=f'LeanCAP.Atlas.step okp{i} join{i} ({proof})'
    put(f'theorem validPath : Valid model pieces := {proof}')
    put("""theorem branch : IsConnected (region model pieces) ∧
    (∀ x ∈ region model pieces, original x = 0) ∧
    ∀ a ∈ pieces, ∃ u, Tracks (graph model a) a.p u ∧ InjOn u (span a.p) ∧
      arc model a = u '' span a.p := by
  refine ⟨validPath.conn,?_,fun a h => traces (validPath.checks a h)⟩
  rintro x ⟨a,_,hx⟩
  funext i
  exact (sameZeros x i).mp (hx.1 i)
#print axioms branch""")
    for q,entry in enumerate(c['folds']):
        d=entry['certificate']
        k=d['pivot']
        p='p'+str(entry['chart'])
        put(f"""def w{q} : Data {2*n+1} := {data(d)}
theorem checked{q} : check (augment model {k}) w{q} = true := by decide +kernel
theorem isolated{q} :
    ∃! z : Vec {2*n+1}, z ∈ closedBall (Cert.center w{q}) (dec w{q}.r) ∧
      sys (augment model {k}) z = 0 ∧ base {n} z ∈ region model pieces ∧
      {p}.phase.real.eval (base {n} z) ∈ Ioo (dec {p}.p.lo) (dec {p}.p.hi) ∧
      TurnAt (border model {k}) (par {n}) (base {n} z) (vel {n} z) ∧
      ∃ u, Tracks (graph model {p}) {p}.p u ∧ u ({p}.phase.real.eval (base {n} z)) = base {n} z :=
  isolate (a := {p}) validPath (by simp [pieces]) checked{q} (by decide +kernel)
#print axioms isolated{q}""")
    # Prove disjointness in state-parameter coordinates, even across different pivots.
    for j,entry in enumerate(c['folds']):
        for i,prev in enumerate(c['folds'][:j]):
            a,b = box(prev['certificate']),box(entry['certificate'])
            k = next(t for t in [*range(n),2*n] if a[t].h<b[t].l or b[t].h<a[t].l)
            lo,hi = ('x','y') if a[k].h<b[k].l else ('y','x')
            coord = f'({k} : Fin {n}).castSucc' if k<n else f'(Fin.last {n})'
            idx = f'(left ({k} : Fin {n}))' if k<n else f'(Fin.last {2*n})'
            put(f"""theorem separate{i}_{j} (x y : Vec {2*n+1})
    (hx : x ∈ closedBall (Cert.center w{i}) (dec w{i}.r))
    (hy : y ∈ closedBall (Cert.center w{j}) (dec w{j}.r)) :
    base {n} x ≠ base {n} y := by
  intro eq
  have e := congrFun eq {coord}
  simp only [basel,basep] at e
  have a := (wide_ok h{lo} {idx}).2
  have b := (wide_ok h{hi} {idx}).1
  norm_num [val,wide,w{i},w{j},D,left] at a b e
  linarith""")
    return '\n'.join(out+[f'end {ns}',''])


def verify(c,exact=False,output=None):
    with tempfile.TemporaryDirectory() as td:
        path=Path(td)
        source = emit(c)
        if exact:
            from counting import count_source
            extension,total = count_source(c)
            if 'GraphCount.exhaust' in extension:
                source='import LeanCAP.GraphCount\n'+source
            body,end = source.rsplit('\nend ',1)
            source = body+'\n'+extension+'\nend '+end
        (path/'Generated.lean').write_text(source)
        env=os.environ.copy()
        paths=[td,str(ROOT)]+[os.path.abspath(p) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
        env['LEAN_PATH']=os.pathsep.join(paths)
        env['ELAN_TOOLCHAIN']=(ROOT/'lean-toolchain').read_text().strip()
        env['LEANCAP_EXPECTED'] = 'LeanCAP.Run.R'+digest(c)
        env['LEANCAP_FOLDS'] = str(len(c['folds']))
        env['LEANCAP_DEGREE'] = 'yes' if 'GraphCount.exhaust' in source else 'no'
        env['LEANCAP_COUNT'] = 'yes' if exact else 'no'
        def run(*args):
            subprocess.run(['lean','-j1','-s','65536',*args],cwd=td,env=env,check=True)
        run('-o','Generated.olean','Generated.lean')
        run('--run',str(ROOT/'ReplayGenerated.lean'))
        run(str(ROOT/'AuditAtlas.lean'))
        if output:
            with open(output,'x') as stream:
                stream.write(source)
        print('PASS LeanCAP.Run.R' +digest(c)+'.branch and',len(c['folds']),'local fold boxes')
        print('chart union verified | local fold boxes',len(c['folds']),'| endpoint coverage unknown')
        if exact:
            print('exact nondegenerate critical point count on chart union',total)
        else:
            print('fold-count completeness unknown')
            if not c['folds']:
                print('No folds certified. Absence has not been proved.')
        return total if exact else None


def main():
    p=argparse.ArgumentParser(description='Validated continuation of a regular one-dimensional solution set')
    p.add_argument('command',choices=['trace','check-path','export-path','inspect-path','count-path'])
    p.add_argument('input')
    p.add_argument('-o','--output')
    p.add_argument('--model')
    p.add_argument('--json',action='store_true',help='report for check-path or count-path')
    p.add_argument('--charts',type=int,default=5)
    p.add_argument("--retries",type=int,default=19,help="maximum step halvings before returning a prefix")
    p.add_argument('--step',default='0.02')
    p.add_argument('--direction',type=int,choices=[-1,1],default=1)
    a=p.parse_args()
    try:
        from results121 import report
        with report(getattr(a,'json',False),a.command) as result:
            if a.command in ('check-path','count-path'):
                require(bool(a.model),'--model is required for verification')
            elif getattr(a,'json',False):
                raise ValueError('--json requires a verification command')
            c=load(a.input)
            if a.command=='trace':
                c=trace(c,a.charts,a.step,a.direction,a.retries)
            if a.model:
                require(digest(load(a.model))==digest(c['model']),'model mismatch')
            check(c)
            if a.command in ('check-path','count-path'):
                result.update(model_bound=True,model_sha256=c['sha256'],certificate_sha256=digest(c))
            print('charts',len(c['charts']),'of',c['requested'],'seams',len(c['seams']),
                  'candidate folds',len(c['folds']),'unresolved samples',c['unresolved'],flush=True)
            for item in c['folds']:
                print('chart',item['chart'],'near parameter',item['certificate']['center'][-1]/D,flush=True)
            if len({digest(t) for t in c['charts']}) < len(c['charts']):
                print('WARNING repeated chart. Traversal progress is unproved.',file=sys.stderr)
            if a.command in ('check-path','count-path'):
                total=verify(c,a.command=='count-path',a.output if a.command=='count-path' else None)
                result.update(verified=True,branch_verified=True,local_folds=len(c['folds']),
                              requested_charts=c['requested'],verified_charts=len(c['charts']),
                              chart_request_complete=c['stop'] is None,
                              repeated_charts=len({digest(x) for x in c['charts']}) < len(c['charts']),
                              theorem='LeanCAP.Run.R'+digest(c)+'.branch')
                if total is not None:
                    result.update(exact_count=total,count_scope='chart_union',fold_completeness='exact_on_chart_union')
            elif a.command in ('trace','export-path'):
                require(a.output,'supply -o output')
                text=emit(c) if a.command=='export-path' else json.dumps(c,indent=2)+'\n'
                with open(a.output,'x') as f:
                    f.write(text)
                print('Candidate written. Use check-path for Lean verification.')
            if a.command not in ('check-path','count-path'):
                print('Candidate only | chart union unverified | local boxes unverified | endpoint coverage unknown | fold-count completeness unknown')
        if c['stop'] is not None:
            p.exit(2,'Only a prefix was obtained: '+str(c['stop'])+'\n')
    except (ValueError,ArithmeticError,OSError,subprocess.CalledProcessError,ImportError,
            RecursionError,TypeError,KeyError,IndexError) as exc:
        p.exit(1,f'UNVERIFIED: {exc}. No conclusion about the missing segment.\n')
