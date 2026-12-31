"""Exact nearest parameter correction on a bounded real polytope."""
import argparse
import hashlib
from itertools import combinations
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from audit170 import expression, number, require
from classify import ROOT, strict


def constraints(d):
    """Return scalar polynomials which must be nonnegative, plus optional matrix."""
    import sympy as s
    require(type(d) is dict and set(d)=={'schema','source','vary','target'} and
            d['schema']=='leancap.reconcile/1','expected leancap.reconcile/1')
    require(type(d['source']) is str and d['source'].strip(),'source required')
    vary=d['vary']
    require(type(vary) is dict and 1<=len(vary)<=3,'vary one to three parameters')
    require(all(re.fullmatch('[a-zA-Z][a-zA-Z0-9_]{0,31}',k) for k in vary),'invalid name')
    symbols={k:s.Symbol(k) for k in vary}
    xs=list(symbols.values())
    rows,base,weights=[],[],[]
    for k,x in symbols.items():
        v=vary[k]
        require(type(v) is list and len(v)==4,'expected [nominal, lower, upper, weight]')
        p,a,b,w=map(number,v)
        require(a<=b and w>0,'reversed domain or nonpositive weight')
        rows.extend([x-a,b-x])
        base.append(p)
        weights.append(w)
    target=d['target']
    require(type(target) is dict,'target required')
    matrix=None
    if set(target)=={'bands'}:
        bands=target['bands']
        require(type(bands) is list and 1<=len(bands)<=8,'expected 1 to 8 bands')
        for band in bands:
            require(type(band) is list and len(band)==3,'expected [lower, expression, upper]')
            lo,hi=number(band[0]),number(band[2])
            require(lo<=hi,'reversed band')
            t=expression(band[1],'python',symbols)
            rows.extend([t-lo,hi-t])
    elif set(target)=={'quiet2'}:
        values=target['quiet2']
        require(type(values) is list and len(values)==4,'expected four matrix entries')
        matrix=[expression(t,'python',symbols) for t in values]
        a,b,c,e=matrix
        rows.extend([-a-e,s.expand(a*e-b*c)])
    elif set(target)=={'audit','adjust','tolerance'}:
        from audit170 import analyze
        case=target['audit']
        analyze(case)
        side=target['adjust']
        tol=number(target['tolerance'])
        require(side in ('left','right') and tol>=0,'expected side and nonnegative tolerance')
        require(vary.keys()<=case[side]['parameters'].keys(),'unknown parameter')
        require(all(number(vary[k][0])==number(case[side]['parameters'][k]) for k in vary),
                'nominal differs from audit')
        states=[s.Symbol(k) for k in case['states']]
        fields=[]
        for which in ('left','right'):
            part=case[which]
            names={k:s.Symbol(k) for k in case['states']+list(part['parameters'])}
            fixed={names[k]:number(v) for k,v in part['parameters'].items()
                   if which!=side or k not in vary}
            fields.append([expression(t,part['language'],names).subs(fixed) for t in part['rhs']])
        for l,r in zip(*fields):
            for coeff in s.Poly(s.expand(r-l),*states).coeffs():
                rows.extend([tol-coeff,tol+coeff])
    else:
        raise ValueError('expected bands, quiet2 or paired audit')
    rows=list(map(s.expand,rows))
    if matrix is None: rows=list(dict.fromkeys(rows))
    require(len(rows)<=24,'too many distinct constraints')
    require(all(s.Poly(t,*xs).total_degree()<=1 for t in rows),'non-affine parameter constraint')
    return xs,base,weights,rows,matrix


def project(xs,base,weights,rows):
    """Enumerate faces. A closest point is the projection onto its active flat."""
    import sympy as s
    n=len(xs)
    A,b=s.linear_eq_to_matrix(rows,xs)
    p=s.Matrix(base)
    inv=s.diag(*(w**-2 for w in weights))
    vertices=set()
    def valid(q):
        return all(v>=0 for v in A*q-b)
    candidates={tuple(p)} if valid(p) else set()
    for size in range(1,n+1):
        for active in combinations(range(len(rows)),size):
            M=A.extract(active,range(n))
            h=b.extract(active,[0])
            if size==n:
                if not M.det(): continue
                q=M.inv()*h
            else:
                gram=M*inv*M.T
                if not gram.det(): continue
                q=p-inv*M.T*gram.inv()*(M*p-h)
            if valid(q):
                candidates.add(tuple(q))
                if size==n: vertices.add(tuple(q))
    if not vertices:
        require(not candidates,'inconsistent vertex search')
        return None
    cost=lambda q:sum((w*(v-u))**2 for w,v,u in zip(weights,q,base))
    best=min(candidates,key=cost)
    center=tuple(sum(v)/len(vertices) for v in zip(*sorted(vertices)))
    slack=A*s.Matrix(center)-b
    radius=min(slack[i]/sum(map(abs,A.row(i))) for i in range(A.rows) if any(A.row(i)))
    alternative=next((q for q in sorted(vertices) if q!=best),None)
    return best,cost(best),center,radius,alternative


def rat(c):
    return f'({c}:ℝ)'


def polynomial(t,xs):
    import sympy as s
    return ' + '.join(rat(c)+''.join(f'*p{i}'+(f'^{e}' if e>1 else '')
        for i,e in enumerate(powers) if e) for powers,c in s.Poly(t,*xs).terms() if c) or rat(0)


def audit_bridge(d,xs,rows):
    """Formal residual identities. For equality, provide both directions using evaluations."""
    import ast
    import sympy as s
    from itertools import product
    target=d['target']
    case=target['audit']
    adjust=target['adjust']
    states=[s.Symbol(k) for k in case['states']]
    qnames=[f'q{i}' for i in range(len(states))]
    pnames=[f'p{i}' for i in range(len(xs))]
    args=' '.join(pnames)
    qs=' '.join(qnames)
    params=f'({args} : ℝ)'
    bind=f'{params} ({qs} : ℝ)'
    lines=[]
    fields=[]
    for side in ('left','right'):
        part=case[side]
        names={k:s.Symbol(k) for k in case['states']+list(part['parameters'])}
        values=dict(zip(case['states'],qnames))
        values.update({k:rat(number(v)) for k,v in part['parameters'].items()})
        if side==adjust: values.update(dict(zip(d['vary'],pnames)))
        fixed={names[k]:number(v) for k,v in part['parameters'].items()
               if side!=adjust or k not in d['vary']}
        def emit(t):
            if isinstance(t,ast.Name): return values[t.id]
            if isinstance(t,ast.Constant): return rat(number(ast.get_source_segment(source,t)))
            if isinstance(t,ast.UnaryOp):
                return '(-'+emit(t.operand)+')' if isinstance(t.op,ast.USub) else emit(t.operand)
            if isinstance(t.op,ast.Pow): return f'({emit(t.left)}^{t.right.value})'
            op={ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Div:'/'}[type(t.op)]
            return f'({emit(t.left)} {op} {emit(t.right)})'
        formulas=[]
        for i,rhs in enumerate(part['rhs']):
            source,tree=expression(rhs,part['language'],names,tree=True)
            formulas.append(expression(rhs,part['language'],names).subs(fixed))
            lines.append(f'def {side}{i} {bind} : ℝ := {emit(tree)}')
        fields.append(formulas)
    identities=[]
    coeffs=[]
    samples=[]
    basis=s.zeros(0,len(xs)+1)
    for i,(l,r) in enumerate(zip(*fields)):
        diff=s.Poly(s.expand(r-l),*states)
        terms=[]
        for powers,c in diff.terms():
            if not c: continue
            coeffs.append(c)
            terms.append('('+polynomial(c,xs)+')'+''.join(
                f'*q{j}^{k}' for j,k in enumerate(powers) if k))
        delta=' + '.join(terms) or '(0:ℝ)'
        lhs=f'right{i} {args} {qs} - left{i} {args} {qs}'
        lines.extend([f'theorem residual{i} {bind} : {lhs} = {delta} := by',
                      f'  unfold right{i} left{i}; ring'])
        identities.append(f'(∀ {qs} : ℝ, {lhs} = 0)')
        if diff.is_zero: continue
        # Select a spanning family of evaluations for the converse implication.
        for point in product(*[range(int(diff.degree(x))+1) for x in states]):
            val=diff.as_expr().subs(dict(zip(states,point)))
            poly=s.Poly(val,*xs)
            row=s.Matrix([[poly.coeff_monomial(x) for x in xs]+[poly.TC()]])
            if basis.col_join(row).rank()>basis.rows:
                basis=basis.col_join(row)
                samples.append((i,' '.join(map(str,point))))
    if number(target['tolerance'])!=0: return lines
    dom=' ∧ '.join('0 ≤ '+polynomial(t,xs) for t in rows[:2*len(xs)])
    # Domain rows are distinct since each coordinate has its own symbol.
    lines += [f'theorem exactFit {params} : fits {args} ↔',
              f"    ({dom}) ∧ "+' ∧ '.join(identities)+' := by',
              '  unfold fits','  constructor','  · intro h',
              '    obtain ⟨'+', '.join(f'h{i}' for i in range(len(rows)))+'⟩ := h']
    for j,c in enumerate(dict.fromkeys(coeffs)):
        lines.append(f'    have c{j} : {polynomial(c,xs)} = 0 := by linarith')
    lines.append('    refine ⟨⟨'+', '.join('h'+str(i) for i in range(2*len(xs)))+'⟩, '+
                 ', '.join('?'+'_' for _ in states)+'⟩')
    rewrites=''.join(', c'+str(i) for i in range(len(dict.fromkeys(coeffs))))
    for i in range(len(states)):
        lines.extend([f'    · intro {qs}',f'      rw [residual{i}] <;> simp only [zero_mul, mul_zero, zero_add, add_zero{rewrites}] <;> ring'])
    lines += ['  · intro h','    obtain ⟨⟨'+', '.join(f'd{i}' for i in range(2*len(xs)))+'⟩, '+
              ', '.join(f'e{i}' for i in range(len(states)))+'⟩ := h']
    for j,(i,pt) in enumerate(samples):
        lines += [f'    have v{j} := e{i} {pt}',f'    rw [residual{i}] at v{j}',f'    ring_nf at v{j}']
    lines += ['    refine ⟨'+', '.join('?'+'_' for _ in rows)+'⟩ <;> linarith']
    return lines


def certificate(d):
    if type(d) is dict and d.get("schema")=="leandog.diffusion/2":
        from studio.diffusion import generate as modes
        return modes(d)
    if type(d) is dict and d.get("schema")=="leandog.floquet/2":
        from studio.floquet import floquet
        return floquet(d)
    if type(d) is dict and d.get("schema") in ("leandog.ricker/2","leandog.cusp/2"):
        from studio.alpha3 import cusp,ricker
        return (cusp if d["schema"]=="leandog.cusp/2" else ricker)(d)
    if type(d) is dict and d.get("schema")=="leandog.branch/2":
        from studio.alpha3 import branch
        return branch(d)
    if type(d) is dict and d.get("schema")=="leandog.energy/2":
        from studio.energy import energy
        return energy(d)
    if type(d) is dict and d.get("schema")=="leandog.track/2":
        from studio.track import arc
        return arc(d)
    if type(d) is dict and d.get("schema")=="leandog.cycle/2":
        from studio.maps import cycle
        return cycle(d)
    if type(d) is dict and d.get("schema")=="leandog.forced/2":
        from studio.forced import forced
        return forced(d)
    if type(d) is dict and d.get("schema")=="leancap.picard/2":
        from studio.proofs import picard
        return picard(d)
    if type(d) is dict and d.get("schema") in ("leancap.map/2","leancap.stuart/2"):
        from studio.proofs import generate
        return generate(d)
    if type(d) is dict and d.get("schema")=="leancap.search/2":
        from studio.proofs import discover
        return discover(d)
    if type(d) is dict and d.get('schema')=='leancap.tube/1':
        from tube1110 import tube
        return tube(d)
    if type(d) is dict and d.get('schema')=='leancap.projection/1':
        from projection1110 import project as nearest_projection
        return nearest_projection(d)
    if type(d) is dict and d.get('schema')=='leancap.grid/1':
        from grid1110 import grid
        return grid(d)
    if type(d) is dict and d.get('schema') in ('leancap.amplitude/1','leancap.return/1'):
        from cycles1110 import periodic
        return periodic(d)
    if type(d) is dict and d.get('schema') in ('leancap.hopf/1','leancap.orbit/1'):
        from polynomial1100 import detect,orbit
        return (detect if d['schema']=='leancap.hopf/1' else orbit)(d)
    if type(d) is dict and d.get('schema')=='leancap.system/1':
        from polynomial1100 import count
        return count(d)
    if type(d) is dict and d.get('schema')=='leancap.family/1':
        from family190 import family
        return family(d)
    if type(d) is dict and d.get('schema')=='leancap.newton/1':
        from newton190 import newton
        return newton(d)
    if type(d) is dict and d.get('schema') in ('leancap.square/1','leancap.nonlinear/1'):
        from nonlinear190 import certificate as nonlinear
        return nonlinear(d)
    if type(d) is dict and d.get('schema') in ('leancap.jordan/1','leancap.triangular/1'):
        from higher190 import count,spectrum
        return (count if d['schema']=='leancap.triangular/1' else spectrum)(d)
    xs,base,weights,rows,matrix=constraints(d)
    result=project(xs,base,weights,rows)
    n=len(xs)
    names=[f'p{i}' for i in range(n)]
    args=' '.join(names)
    params=f'({args} : ℝ)'
    vector=lambda q:' '.join(map(rat,q))
    prop=lambda t:polynomial(t,xs)
    ands=lambda a:' ∧ '.join(a)
    hs=', '.join(f'h{i}' for i in range(len(rows)))
    hyps=f'  unfold fits at h\n  obtain ⟨{hs}⟩ := h'
    domain=ands(['0 ≤ '+prop(t) for t in rows])
    cost=lambda q:' + '.join(f'{rat(w*w)} * ({x} - {rat(a)})^2' for w,x,a in zip(weights,names,q))
    lines=['import LeanCAP.Spectral','open LeanCAP.Spectral','namespace GlobalCheck',
           'noncomputable section','set_option maxHeartbeats 4000000',
           f'def fits {params} : Prop := {domain}',f'def cost {params} : ℝ := {cost(base)}']
    report={'parameters':list(d['vary']),'nonnegative_constraints':list(map(str,rows)),
            'objective':'sum of squared weighted changes'}
    if 'audit' in d['target']: lines+=audit_bridge(d,xs,rows)
    if matrix is not None:
        entries=' '.join('('+prop(t)+')' for t in matrix)
        box=ands(['0 ≤ '+prop(t) for t in rows[:2*n]])
        a,b,c,e=matrix
        import sympy as s
        trace=prop(-a-e)
        det=prop(s.expand(a*e-b*c))
        lines += [f'theorem spectral {params} : fits {args} ↔',
                  f'    ({box}) ∧ Quiet (det2 {entries}) := by',
                  f'  have eq : det2 {entries} = quad ({trace}) ({det}) := by',
                  '    funext z; unfold det2 quad; push_cast; ring',
                  '  rw [eq, quadratic]','  unfold fits','  simp only [and_assoc]']
    if result is None:
        lines += [f'theorem impossible {params} : ¬ fits {args} := by',
                  '  intro h',hyps,'  linarith','#print axioms impossible']
        report['outcome']='impossible'
    else:
        best,value,center,radius,other=result
        fixed=vector(best)
        lines += [f'theorem feasible : fits {fixed} := by norm_num [fits]',
                  f'theorem attained : cost {fixed} = {rat(value)} := by norm_num [cost]',
                  f'theorem projection {params} (h : fits {args}) :',
                  f'    cost {fixed} + ({cost(best)}) ≤ cost {args} := by',
                  hyps,'  unfold cost','  ring_nf at * <;> linarith',
                  f'theorem minimal {params} (h : fits {args}) : cost {fixed} ≤ cost {args} := by',
                  f'  have bound := projection {args} h']
        squares=[]
        for i,(x,v,w) in enumerate(zip(names,best,weights)):
            term=f'{rat(w*w)} * ({x} - {rat(v)})^2'
            lines.append(f'  have s{i} : 0 ≤ {term} := by positivity')
            squares.append(f's{i}')
        lines += ['  linarith only [bound, '+', '.join(squares)+']','#print axioms minimal']
        report.update(outcome='feasible',nearest=list(map(str,best)),cost=str(value),
                      identifiable=other is None,robust_box=None)
        if other is None:
            eqs=ands([f'{x} = {rat(v)}' for x,v in zip(names,best)])
            lines += [f'theorem identifiable {params} (h : fits {args}) : {eqs} := by',
                      hyps,'  '+('refine ⟨'+', '.join(['?_']*n)+'⟩ <;> ' if n>1 else '')+'linarith']
        else:
            j=next(i for i in range(n) if best[i]!=other[i])
            lines += [f'theorem alternative : fits {vector(other)} ∧ {rat(best[j])} ≠ {rat(other[j])} := by',
                      '  norm_num [fits]']
            report['alternative']=list(map(str,other))
        if radius>0:
            bounds=[(v-radius,v+radius) for v in center]
            assumptions=' '.join(f'(l{i} : {rat(a)} ≤ p{i}) (u{i} : p{i} ≤ {rat(b)})'
                                 for i,(a,b) in enumerate(bounds))
            lines += [f'theorem positiveWidth : 0 < {rat(radius)} := by norm_num',
                      f'theorem robust {params} {assumptions} : fits {args} := by',
                      '  unfold fits','  refine ⟨'+', '.join(['?_']*len(rows))+'⟩ <;> linarith']
            report['robust_box']=[[str(a),str(b)] for a,b in bounds]
    lines += ['end','end GlobalCheck','']
    return '\n'.join(lines),report


def replay(src):
    with tempfile.TemporaryDirectory() as directory:
        env=os.environ.copy()
        env['LEAN_PATH']=os.pathsep.join([directory,str(ROOT)]+[os.path.abspath(p)
            for p in env.get('LEAN_PATH','').split(os.pathsep) if p])
        env['ELAN_TOOLCHAIN']=(ROOT/'lean-toolchain').read_text().strip()
        Path(directory,'GlobalCheck.lean').write_text(src)
        def run(*args):
            p=subprocess.run(['lean','-j1',*args],cwd=directory,env=env,text=True,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if p.returncode: raise ValueError(p.stdout or 'Lean failed')
            return p.stdout
        log=run('-o','GlobalCheck.olean','GlobalCheck.lean')
        kernel=run('--run',str(ROOT/'ReplayGlobal.lean'))
        audit=run(str(ROOT/'AuditBatch.lean'))
        require(re.search(r'PASS: 1 modules, [1-9][0-9]* theorem entries replayed',kernel)
                and 'PASS batch audit' in audit,'missing kernel or axiom audit')
        return log+kernel+audit


def reconcile(path,out,preview=False):
    require(not out.exists(),'output path already exists')
    raw=path.read_bytes()
    require(len(raw)<=65536,'input too large')
    src,report=certificate(json.loads(raw.decode(),object_pairs_hook=strict))
    log='unverified preview' if preview else replay(src)
    report['status']='unverified' if preview else 'lean-replayed'
    report['input_sha256']=hashlib.sha256(raw).hexdigest()
    with tempfile.TemporaryDirectory(dir=out.parent) as temp:
        stage=Path(temp)/'evidence'
        stage.mkdir()
        (stage/'input.json').write_bytes(raw)
        (stage/'GlobalCheck.lean').write_text(src)
        (stage/'report.json').write_text(json.dumps(report,indent=2)+'\n')
        (stage/'verification.log').write_text(log)
        (stage/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+
            '  '+p.name+'\n' for p in sorted(stage.iterdir())))
        stage.rename(out)
    return report


def main(command='reconcile'):
    parser=argparse.ArgumentParser(prog='leancap '+command,description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--preview',action='store_true',help='unverified proposals only')
    args=parser.parse_args()
    try: print(json.dumps(reconcile(args.input,args.output,args.preview),indent=2))
    except (ValueError,TypeError,SyntaxError,OSError,RecursionError) as e: parser.error(str(e))
