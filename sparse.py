"""Translate sparse rational polynomials to Lean. No text from JSON is evaluated."""
import argparse,json,math,re
from fractions import Fraction as Q
from pathlib import Path
import sympy as sp

def rational(x):
    if type(x) is int or (type(x) is str and re.fullmatch(r'-?[0-9]+(?:/[1-9][0-9]*)?',x)):
        return sp.Rational(Q(x).numerator,Q(x).denominator)
    raise ValueError('expected an integer or rational string')

def lit(x):
    return f'({x.p}/{x.q})' if x.q!=1 else f'({x.p})'

def vec(xs):
    return '!['+', '.join(xs)+']'

def generate(d,ns):
    if not re.fullmatch('[A-Z][A-Za-z0-9]*',ns): raise ValueError('invalid namespace')
    solving='inverse' in d
    if set(d)!={'center','radius','system','limits'}|({'inverse'} if solving else set()):
        raise ValueError('unexpected or missing keys')
    c=list(map(rational,d['center']))
    n=len(c)
    r=rational(d['radius'])
    a,q=map(rational,d['limits'])
    if not n or r<=0 or not d['system']: raise ValueError('empty system or invalid box')
    z=sp.symbols('z:'+str(n))
    def term(row):
        coef,exp=row
        if len(exp)!=n or any(type(i) is not int or i<0 for i in exp):
            raise ValueError('exponent vector')
        return rational(coef)*math.prod(x**i for x,i in zip(z,exp))
    F=[sum(map(term,row),sp.S.Zero) for row in d['system']]
    m=len(F)
    shifted=sp.Matrix([f.xreplace(dict(zip(z,[v+b for v,b in zip(z,c)]))) for f in F])
    if solving:
        B=sp.Matrix([[rational(x) for x in row] for row in d['inverse']])
        if m!=n or B.shape!=(n,n) or not B.det(): raise ValueError('need a nonsingular square matrix')
        J=B.inv()
        G=sp.Matrix(z)-B*shifted
    else:
        G=shifted
    def expr(p):
        terms=[]; proofs=[]
        for ex,b in sp.Poly(p,*z).terms():
            s=lit(b)
            proof=f'(konst (n := {n}) {lit(r)} {s})'
            for i,k in enumerate(ex):
                for _ in range(k):
                    s+=f' * x {i}'
                    proof=f'({proof}.times (coord (by norm_num) ({i} : Fin {n})))'
            terms.append(s); proofs.append(proof)
        h=proofs[0]
        for v in proofs[1:]: h=f'({h}.plus {v})'
        return ' + '.join(terms),h
    rows=[expr(p) for p in G]
    out=['import LeanCAP.Box','open LeanCAP.Box Metric',f'namespace LeanCAP.{ns}',
         'noncomputable section','set_option maxHeartbeats 4000000',
         f'def center : V {n} := '+vec(list(map(lit,c))),
         f'def F (x : V {n}) : V {m} := '+vec([expr(p)[0] for p in F]),
         f'def T (x : V {n}) : V {m} := '+vec([v for v,h in rows])]
    for i,(v,h) in enumerate(rows):
        out += [f'theorem row{i} : Bound {lit(r)} (fun x => T x {i}) {lit(a)} {lit(q)} := by',
                f'  exact {h}.relax (by norm_num) (by norm_num)']
    out += [f'theorem rows (i : Fin {m}) : Bound {lit(r)} (fun x => T x i) {lit(a)} {lit(q)} := by',
            '  fin_cases i']
    out += [f'  · exact row{i}' for i in range(m)]
    if solving:
        def dot(M,i,f):
            return ' + '.join(lit(M[i,j])+' * ('+f(j)+')' for j in range(n))
        out += [f'theorem bridge (z : V {n}) : T z = z ↔ F (z + center) = 0 := by','  constructor']
        for direction in (0,1):
            out += ['  · intro h','    funext i','    fin_cases i']
            for i in range(n):
                if not direction:
                    lhs=f'F (z + center) {i}'
                    rhs=dot(J,i,lambda j:f'z {j} - T z {j}')
                else:
                    lhs=f'T z {i} - z {i}'
                    rhs=dot(-B,i,lambda j:f'F (z + center) {j}')
                out += [f'    · have e : {lhs} = {rhs} := by',
                        '        simp [F,T,center]\n        all_goals ring','      rw [h] at e',
                        '      simpa using e' if not direction else '      apply sub_eq_zero.mp; simpa using e']
        out += [f'theorem validated : ∃! x, x ∈ closedBall center {lit(r)} ∧ F x = 0 := by',
                f'  apply solve (q := {lit(q)}) (by norm_num) (by norm_num) (by norm_num) bridge',
                '  intro i', '  exact (rows i).relax (by norm_num) le_rfl']
    else:
        out += [f'theorem bounds (i : Fin {m}) : Bound {lit(r)} (fun x => F (x + center) i) {lit(a)} {lit(q)} := by',
                '  have e : (fun x => F (x + center) i) = (fun x => T x i) := by',
                '    funext x; fin_cases i <;> simp [F,T,center] <;> ring','  rw [e]; exact rows i']
    return '\n'.join(out+['end',f'end LeanCAP.{ns}',''])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path)
    p.add_argument('namespace')
    args=p.parse_args()
    print(generate(json.loads(args.input.read_text()),args.namespace),end='')
