"""Fold discovery is untrusted. Offline checking regenerates Lean from data only."""
import argparse, hashlib, json, math, os, re, subprocess, sys, tempfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
D = 1 << 256
MODEL = 'leancap.model/1'
CERT = 'leancap.fold/1'


def require(p, msg):
    if not p:
        raise ValueError(msg)


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), 'duplicate JSON field')
    return dict(pairs)


def load(path):
    return json.loads(Path(path).read_text(), object_pairs_hook=unique)


def digest(m):
    return hashlib.sha256(json.dumps(m, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def number(a):
    require(type(a) is int or (type(a) is str and
            re.fullmatch(r'-?[0-9]+(?:/[1-9][0-9]*|\.[0-9]+)?', a)), 'expected integer or exact numeric string')
    return Fraction(a)


def normalize(e, names):
    """Return integer expression and a strictly positive row denominator."""
    if type(e) is str and e in names:
        return e, 1
    if type(e) is not list:
        x = number(e)
        return x.numerator, x.denominator
    require(len(e) in (2, 3), 'expression arity')
    op = e[0]
    a, b = normalize(e[1], names)
    if op == 'exp' and len(e) == 2:
        require(b == 1, 'exp requires an integral-coefficient argument')
        return [op, a], 1
    require(op in ('+', '*') and len(e) == 3, 'expected binary + or * or unary exp')
    c, d = normalize(e[2], names)
    if op == '*':
        return ['*', a, c], b*d
    l = math.lcm(b, d)
    def scale(x, k):
        return x if k == 1 else ['*', k, x]
    return ['+', scale(a, l//b), scale(c, l//d)], l


def parse(m):
    require(type(m) is dict and set(m) == {'schema','states','parameter','equations','seed'}
            and m['schema'] == MODEL, 'model schema or keys')
    require(type(m['states']) is list and m['states'], 'empty states')
    names = m['states'] + [m['parameter']]
    require(all(type(a) is str and re.fullmatch('[A-Za-z][A-Za-z0-9_]*', a) for a in names)
            and len(set(names)) == len(names), 'invalid or repeated variable')
    for key, n in [('seed', len(names)), ('equations', len(names)-1)]:
        require(type(m[key]) is list and len(m[key]) == n, key+' dimension')
    return names, [normalize(e, names) for e in m['equations']], list(map(number, m['seed']))


def evaluate(e, env, exp):
    if type(e) is not list:
        return env[e] if type(e) is str else env[None](e)
    a = evaluate(e[1], env, exp)
    if e[0] == 'exp':
        return exp(a)
    b = evaluate(e[2], env, exp)
    return a+b if e[0] == '+' else a*b


def discover(model):
    import sympy as s
    from mpmath import mp
    mp.dps = 90
    names, rows, seed = parse(model)
    n = len(rows)
    x = s.symbols(f'x0:{n}')
    v = s.symbols(f'v0:{n}')
    p = s.Symbol('p')
    args = (*x, *v, p)
    env = dict(zip(names, (*x, p)))
    env[None] = s.Integer
    F = s.Matrix([evaluate(e, env, s.exp) for e,d in rows])
    J = F.jacobian(x)
    start = [mp.mpf(z.numerator)/z.denominator for z in seed]
    A = s.lambdify((*x,p), J, 'mpmath')(*start)
    _, _, V = mp.svd(A)
    w = [V[n-1,i] for i in range(n)]
    G = F.col_join(J*s.Matrix(v))
    failures = []
    for k in sorted(range(n), key=lambda j:-abs(w[j])):
        H = G.col_join(s.Matrix([v[k]-1]))
        f = s.lambdify(args, H, 'mpmath')
        df = s.lambdify(args, H.jacobian(args), 'mpmath')
        u = [a/w[k] for a in w] if abs(w[k]) > mp.mpf('1e-20') else [int(i==k) for i in range(n)]
        z = mp.matrix(start[:-1]+u+start[-1:])
        try:
            for step in range(30):
                r = f(*z)
                if mp.norm(r, mp.inf) < mp.mpf('1e-72'):
                    break
                z -= mp.lu_solve(df(*z), r)
            else:
                raise ValueError('Newton did not converge')
            B = df(*z)**-1
            def quant(t):
                return int(mp.nint(D*t))
            c = dict(schema=CERT, model=model, sha256=digest(model), pivot=k,
                     center=list(map(quant,z)), inverse=[list(map(quant,r)) for r in B.tolist()],
                     radius=1 << 176)
            validate(c)
            return c
        except (ValueError, ZeroDivisionError, OverflowError) as exc:
            failures.append(f'{names[k]}: {exc or "singular derivative"}')
    raise ValueError('search inconclusive. '+' / '.join(failures))


class I:
    """Outward dyadic arithmetic. Unlike Lean, exp uses a direct Taylor sum."""
    def __init__(self, lo, hi=None):
        self.l, self.h = lo, lo if hi is None else hi

    def __add__(a,b):
        return I(a.l+b.l, a.h+b.h)

    def __mul__(a,b):
        p = (a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h)
        return I(min(p)//D, -(-max(p)//D))

    def mag(a):
        return max(abs(a.l),abs(a.h))

    def exp(a):
        require(a.mag() <= 2*D, 'exp argument outside [-2,2]')
        # The remainder on [-2,2] is bounded by 8*2^97/97! < 2^-256.
        def endpoint(x):
            term = acc = I(D)
            for j in range(1,97):
                t = term*I(x)
                term = I(t.l//j, -(-t.h//j))
                acc = acc+term
            return acc
        return I(endpoint(a.l).l-1, endpoint(a.h).h+1)


class Jet:
    """A value, two directional derivatives and their mixed derivative."""
    def __init__(self, a, b=I(0), c=I(0), d=I(0)):
        self.a,self.b,self.c,self.d = a,b,c,d

    def __add__(x,y):
        return Jet(x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d)

    def __mul__(x,y):
        return Jet(x.a*y.a, x.b*y.a+x.a*y.b, x.c*y.a+x.a*y.c,
                   x.d*y.a+x.b*y.c+x.c*y.b+x.a*y.d)

    def exp(x):
        e = x.a.exp()
        return Jet(e, e*x.b, e*x.c, e*(x.d+x.b*x.c))


def validate(c):
    require(type(c) is dict and set(c)=={'schema','model','sha256','pivot','center','inverse','radius'}
            and c['schema']==CERT, 'certificate schema or keys')
    names,rows,_ = parse(c['model'])
    require(digest(c['model'])==c['sha256'], 'model fingerprint')
    n = len(rows)
    m = 2*n+1
    k,z,B,r = (c[key] for key in ('pivot','center','inverse','radius'))
    require(type(k) is int and 0<=k<n, 'pivot')
    require(type(r) is int and r>0, 'radius')
    require(type(B) is list and len(B)==m and all(type(v) is list and len(v)==m
            and all(type(a) is int for a in v) for v in [z]+B), 'witness shape or integer')

    def column(j, width):
        t = [I(x-width,x+width) for x in z]
        def delta(i):
            return I(D if j==i else 0)
        env = {names[i]:Jet(t[i],t[n+i],delta(i),delta(n+i)) for i in range(n)}
        env[names[-1]] = Jet(t[-1],I(0),delta(m-1))
        env[None] = lambda x:Jet(I(x*D))
        a = [evaluate(e, env, Jet.exp) for e,_ in rows]
        if j is None:
            return [x.a for x in a]+[x.b for x in a]+[t[n+k]+I(-D)]
        return [x.c for x in a]+[x.d for x in a]+[delta(n+k)]

    f = column(None,0)
    J = [column(j,r) for j in range(m)]
    def dot(row,col):
        return sum((I(-a)*b for a,b in zip(row,col)),I(0))
    Y = max(dot(row,f).mag() for row in B)
    Q = max(sum((I(D if i==j else 0)+dot(row,col)).mag()
                for j,col in enumerate(J)) for i,row in enumerate(B))
    require(4*Y<=r, 'residual exceeds radius/4')
    require(2*Q<=D, 'defect exceeds 1/2')
    return Y,Q


def code(e, names):
    if type(e) is int:
        return f'(const ({e}))'
    if type(e) is str:
        return f'(var {names.index(e)})'
    op = {'+':'plus','*':'times','exp':'exponential'}[e[0]]
    return '('+op+' '+' '.join(code(a,names) for a in e[1:])+')'


def direct(e,names):
    if type(e) is str and e in names:
        return f'(x {names.index(e)})'
    if type(e) is not list:
        a = number(e)
        return f'(({a.numerator} : ℝ) / {a.denominator})'
    if e[0]=='exp':
        return '(Real.exp '+direct(e[1],names)+')'
    return '('+direct(e[1],names)+e[0]+direct(e[2],names)+')'


def vec(xs):
    return '!['+', '.join(map(str,xs))+']'


def render(c):
    m = c['model']
    names,rows,_ = parse(m)
    n = len(rows)
    size = 2*n+1
    k = c['pivot']
    ns = 'LeanCAP.Input.M'+digest(m)
    return f"""import LeanCAP.Engine
-- Coordinates: {', '.join(names)}. Pivot: {names[k]}.
namespace {ns}
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model {n} := {vec(code(e,names) for e,d in rows)}
noncomputable def original (x : Vec {n+1}) : Vec {n} :=
  {vec(direct(e,names) for e in m['equations'])}
def scale : Fin {n} → ℕ := {vec(d for _,d in rows)}

theorem translation (x : Vec {n+1}) (i : Fin {n}) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec {n+1}) (i : Fin {n}) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data {size} where
  c := {vec(c['center'])}
  B := {vec(vec(r) for r in c['inverse'])}
  r := {c['radius']}

theorem checked : check (augment model {k}) witness = true := by decide +kernel

theorem fold :
    ∃! z : Vec {size}, z ∈ closedBall (center witness) (dec witness.r) ∧
      sys (augment model {k}) z = 0 ∧
      (∀ i, dec (witness.c i - witness.r) ≤ z i ∧ z i ≤ dec (witness.c i + witness.r)) ∧
      Bijective (fderiv ℝ (sys (augment model {k})) z) ∧
      TurnAt (border model {k}) (par {n}) (base {n} z) (vel {n} z) ∧ original (base {n} z) = 0 := by
  obtain ⟨z,⟨hz,e,b,r,t⟩,u⟩ := Engine.fold (f := model) (k := {k}) checked
  refine ⟨z,⟨hz,e,b,r,t,?_⟩,fun y h => u y ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩⟩
  funext i
  apply (sameZeros _ i).mp
  rw [← (matches_auto model {k}).primal z i,e]
  rfl
#print axioms fold
end {ns}
"""


def replay(c):
    """No supplied Lean source or binary is executed. Build in a fresh directory."""
    with tempfile.TemporaryDirectory() as td:
        folder = Path(td)
        (folder/'Generated.lean').write_text(render(c))
        env = os.environ.copy()
        paths = [td, str(ROOT)] + [os.path.abspath(p) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
        env['LEAN_PATH'] = os.pathsep.join(paths)
        env['ELAN_TOOLCHAIN'] = (ROOT/'lean-toolchain').read_text().strip()
        def run(*args):
            subprocess.run(['lean','-j1','-s','65536',*args],env=env,cwd=td,check=True)
        run('-o','Generated.olean','Generated.lean')
        run('--run',str(ROOT/'ReplayGenerated.lean'))
        run(str(ROOT/'AuditGenerated.lean'))


def main():
    ap = argparse.ArgumentParser(description='Local simple fold certification')
    sub = ap.add_subparsers(dest='action',required=True)
    for action in ('discover','verify','export','inspect'):
        p = sub.add_parser(action)
        p.add_argument('input',type=Path)
        if action=='verify':
            p.add_argument('--json',action='store_true',help='machine-readable verification report')
        if action!='discover':
            p.add_argument('--model',type=Path,help='require an independently supplied model')
        if action in ('discover','export'):
            p.add_argument('-o','--output',type=Path,required=True)
    a = ap.parse_args()
    try:
        from results121 import report
        with report(getattr(a,'json',False),a.action) as result:
            if a.action=='verify':
                require(bool(a.model),'--model is required for verification')
            elif getattr(a,'json',False):
                raise ValueError('--json requires a verification command')
            c = load(a.input)
            if a.action=='discover':
                c = discover(c)
            else:
                if a.model:
                    require(digest(load(a.model))==digest(c['model']), 'different input model')
            Y,Q = validate(c)
            if a.action=='verify':
                result.update(model_bound=True,model_sha256=c['sha256'],certificate_sha256=digest(c))
            names = c['model']['states']
            print('model',c['sha256'],'pivot',names[c['pivot']],'augmented dimension',len(c['center']))
            print('independent arithmetic Y=%.4g Q=%.4g radius=%.4g'%(Y/D,Q/D,c['radius']/D))
            if a.action=='verify':
                replay(c)
                result.update(verified=True,local_folds=1,theorem="LeanCAP.Input.M"+c["sha256"]+".fold")
                print('PASS LeanCAP.Input.M'+c['sha256']+'.fold')
            elif a.action in ('discover','export'):
                data = json.dumps(c,indent=2)+'\n' if a.action=='discover' else render(c)
                with a.output.open('x') as f:
                    f.write(data)
                print('Wrote',a.output,'(candidate only, use verify)')
            else:
                print('Candidate only | use verify for Lean certification')
                labels = ([f'state[{i}]({s})' for i,s in enumerate(names)]
                          + [f'tangent[{i}]({s})' for i,s in enumerate(names)]
                          + [f"parameter({c['model']['parameter']})"])
                for name,x in zip(labels,c['center'],strict=True):
                    print(name, f'[{x-c["radius"]}, {x+c["radius"]}] / 2^256', 'near %.14g'%(x/D))
    except (ValueError,ArithmeticError,OSError,subprocess.CalledProcessError,ImportError,
            RecursionError,TypeError,KeyError) as exc:
        ap.exit(1,f'UNVERIFIED: {exc}. No conclusion about existence.\n')
