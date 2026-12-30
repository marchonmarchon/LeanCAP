"""Small exact polynomial vector fields with a fixed additive mode matrix."""
import argparse
from fractions import Fraction as Q
from pathlib import Path
from math import prod
import json
import re
from classify import strict, verify


def rational(v):
    if type(v) is not str or not re.fullmatch(r"-?[0-9]{1,12}(/[1-9][0-9]{0,11})?", v):
        raise ValueError("expected exact rational string")
    return Q(v)


def vector(v, n):
    if type(v) is not list or len(v) != n:
        raise ValueError(f"expected list of length {n}")
    return v


def parse(text, *, enclosure=False):
    d = json.loads(text, object_pairs_hook=strict)
    schema = 'leancap.enclose/1' if enclosure else 'leancap.spectrum/1'
    key = 'errors' if enclosure else 'offset'
    sizes = range(2,9) if enclosure else (2,3)
    if (type(d) is not dict or d.get("schema") != schema
            or set(d) - {"schema", "field", "point", key}
            or type(d.get("point")) is not list or len(d["point"]) not in sizes):
        raise ValueError(f"expected {schema} with dimension in {list(sizes)}")
    n = len(d["point"])
    p = list(map(rational, d["point"]))
    M = [[rational(x) for x in vector(row, n)]
         for row in vector(d.get(key, [["0"]*n]*n), n)]
    rows = []
    for row in vector(d.get("field"), n):
        if type(row) is not list or len(row) > 12:
            raise ValueError("at most 12 monomials per component")
        terms = []
        for term in row:
            c, *powers = vector(term, n+1)
            if any(type(i) is not int or i < 0 for i in powers) or sum(powers) > 4:
                raise ValueError("invalid exponent or total degree above four")
            terms.append((rational(c), powers))
        rows.append(terms)
    return p, M, rows


def evaluate(row, p, j=None):
    total = Q(0)
    for c, ex in row:
        powers = ex.copy()
        if j is not None:
            c *= powers[j]
            if not c:
                continue
            powers[j] -= 1
        total += c * prod(x**e for x, e in zip(p, powers))
    return total


def coeffs(m):
    if len(m) == 2:
        (a,b),(c,d) = m
        return [-a-d, a*d-b*c]
    (a,b,c),(d,e,f),(g,h,i) = m
    return [-a-e-i, a*e+a*i+e*i-b*d-c*g-f*h,
            -a*(e*i-f*h)+b*(d*i-f*g)-c*(d*h-e*g)]


def row_source(row):
    text = []
    proof = None
    for c, ex in row or [(0, [])]:
        t = f"({c})"
        h = f"(hasDerivAt_const (0:ℝ) ({c}:ℝ))"
        for j, k in enumerate(ex):
            if k:
                t += f"*x{j}^{k}"
                h = f"({h}.mul (dx{j}.pow {k}))"
        text.append(t)
        proof = h if proof is None else f"({proof}.add {h})"
    return " + ".join(text), proof


def field_proof(p,rows,J,enclosure=None):
    n = len(p)
    I = range(n)
    names = ' '.join(f'x{i}' for i in I)
    dirs = ' '.join(f'd{i}' for i in I)
    pt = ' '.join(f'({v})' for v in p)
    path = ' '.join(f'(({v})+t*d{i})' for i,v in enumerate(p))
    pre = ['import LeanCAP.Spectral','open LeanCAP.Spectral','namespace GlobalCheck',
           'set_option maxHeartbeats 4000000','noncomputable section']
    eq, der, proofs = [], [], []
    if enclosure:
        pre[0]="import LeanCAP.Enclose"
        pre[1]="open LeanCAP.Enclose"
        pre.append(enclosure)
    for i,row in enumerate(rows):
        expr, proof = row_source(row)
        pre.append(f'def f{i} ({names} : ℝ) : ℝ := {expr}')
        eq.append(f'f{i} {pt} = 0')
        linear = ' + '.join(f'({v})*d{j}' for j,v in enumerate(J[i]))
        if enclosure:
            linear = ' + '.join(f'M {i} {j}*d{j}' for j in I)
        der.append(f'HasDerivAt (fun t : ℝ => f{i} {path}) ({linear}) 0')
        proofs.append(f'  · convert {proof} using 1 <;> simp [Pi.pow_apply{", M" if enclosure else ""}] <;> ring')
    pre.append('def Equilibrium : Prop := '+' ∧ '.join(eq))
    pre.append('def Jacobian : Prop := ∀ ('+dirs+' : ℝ),\n  '+' ∧\n  '.join(der))
    pre.append('theorem equilibrium : Equilibrium := by norm_num [Equilibrium, '+', '.join(f'f{i}' for i in I)+']')
    pre.append('theorem jacobian : Jacobian := by\n  intro '+dirs)
    for i,v in enumerate(p):
        pre.append(f"  have dx{i} := (hasDerivAt_const (0:ℝ) ({v}:ℝ)).add ((hasDerivAt_id' (0:ℝ)).mul_const d{i})")
    pre.extend(['  refine ⟨'+', '.join('?'+'_' for _ in I)+'⟩',*proofs])
    return pre


def proposal(text):
    p, M, rows = parse(text)
    n = len(p)
    I = range(n)
    if any(evaluate(row, p) for row in rows):
        raise ValueError("the point is not an equilibrium")
    J = [[evaluate(row,p,j) for j in I] for row in rows]
    A = [[J[i][j]+M[i][j] for j in I] for i in I]
    c = coeffs(A)
    tests = c if n == 2 else c + [c[0]*c[1]-c[2]]
    status = 'Growing' if min(tests)<0 else 'Stable' if min(tests)>0 else 'Quiet'
    pre=field_proof(p,rows,J)
    entries = ' '.join(f'(({J[i][j]})+({M[i][j]}))' for i in I for j in I)
    poly = 'quad' if n==2 else 'cubic'
    vals = ' '.join(f'({x})' for x in c)
    pre.extend([f'def P := det{n} {entries}',
                f'theorem characteristic : P = {poly} {vals} := by',
                f'  funext z; unfold P det{n} {poly}; push_cast; ring',
                f'theorem spectral : {status} P := by','  rw [characteristic]'])
    crit = 'quadratic' if n==2 else 'hurwitz'
    if status == 'Stable':
        pre.append(f"  apply {crit if n==2 else 'cubic'}Strict <;> norm_num")
    elif status == 'Growing':
        pre.append(f'  apply growth; rw [{crit}]; norm_num')
    else:
        pre.append(f'  rw [{crit}]; norm_num')
    pre.extend([f'theorem result : Equilibrium ∧ Jacobian ∧ {status} P :=',
                '  ⟨equilibrium, jacobian, spectral⟩','#print axioms result','end','end GlobalCheck',''])
    matrix = lambda m: [list(map(str,row)) for row in m]
    return '\n'.join(pre), dict(jacobian=matrix(J),matrix=matrix(A),
            monic_coefficients=list(map(str,c)),claim=status)


def main():
    ap=argparse.ArgumentParser(prog="leancap spectrum",description=__doc__)
    ap.add_argument("input",type=Path)
    ap.add_argument("--emit",type=Path)
    ap.add_argument("--preview",action="store_true")
    args=ap.parse_args()
    try:
        from certify160 import generate
        src,res=generate(args.input.read_text())
        if not args.preview:
            verify(src,spectral=True,extension='coefficients' in res or res['claim'] in ['Enclosed','hopf','pitchfork','transcritical'])
        if args.emit:
            with args.emit.open('x') as f:
                f.write(src)
        print(json.dumps(dict(res,status='unverified' if args.preview else 'lean-replayed')))
    except (ValueError,OSError,RecursionError) as e:
        ap.error(str(e))
