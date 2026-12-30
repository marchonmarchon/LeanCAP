"""Enclosures for exact polynomial Jacobians and entrywise uncertainty."""
from fractions import Fraction as Q
from spectrum import parse,field_proof,evaluate


def lookup(names,values):
    if not names:
        return '('+str(values)+')'
    els=lookup(names[1:],values[-1])
    for i in reversed(range(len(values)-1)):
        els=f'(if {names[0]}.val = {i} then {lookup(names[1:],values[i])} else {els})'
    return els


def enclosure(text, exact=False):
    p,R,rows=parse(text,enclosure=True)
    if any(x<0 for row in R for x in row):
        raise ValueError("errors must be nonnegative")
    if any(evaluate(row,p) for row in rows):
        raise ValueError("point is not an equilibrium")
    n=len(p)
    M=[[evaluate(row,p,j) for j in range(n)] for row in rows]
    radii=[sum(abs(v) for j,v in enumerate(row) if i!=j)+sum(R[i]) for i,row in enumerate(M)]
    lo=min(row[i]-radii[i] for i,row in enumerate(M))
    hi=max(row[i]+radii[i] for i,row in enumerate(M))
    def matrix(name,values):
        return f'def {name} : Mat {n} := fun i j => '+lookup('ij',values)
    pre=field_proof(p,rows,M,matrix('M',M))
    pre.append(matrix('R',R))
    claim=f'Enclosed M R ({lo}) ({hi})'
    pre.extend([f'theorem bounds : {claim} := by',
                '  apply enclose','  intro i','  fin_cases i <;> norm_num [radius, M, R, Fin.sum_univ_succ]'])
    extra={}
    proofs=['equilibrium','jacobian','bounds']
    if exact:
        from exact160 import certificate
        lines,goal,coeffs=certificate(M,lookup)
        pre.extend(lines)
        claim+=f' ∧ ({goal})'
        proofs.append('complete')
        extra['nominal_spectrum_polynomial']=coeffs
    if hi>0 and n<=5:
        from witness160 import propose
        proof=propose(M)
        if proof:
            lines,goal,bracket=proof
            pre.extend(lines)
            claim+=f' ∧ ({goal})'
            proofs.append('positive')
            extra['nominal_positive_root']=bracket
    pre.extend([f'theorem result : Equilibrium ∧ Jacobian ∧ {claim} :=',
                '  ⟨'+','.join(proofs)+'⟩','#print axioms result','end','end GlobalCheck',''])
    return '\n'.join(pre),dict(**extra,jacobian=[list(map(str,row)) for row in M],radii=list(map(str,radii)),
        real_part=[str(lo),str(hi)],claim='Enclosed')



def family(d):
    """Recognize an exact parameter polynomial after merging repeated terms."""
    from spectrum import rational,vector
    if set(d)-{'schema','field','tolerance'} or 'field' not in d or type(d['field']) is not list or len(d['field']) not in [1,2]:
        raise ValueError('expected one or two polynomial components')
    n=len(d['field'])
    terms=[]
    funcs=[]
    variables='x p' if n==1 else 'x y p'
    for i,row in enumerate(d['field']):
        if type(row) is not list or not 1<=len(row)<=16:
            raise ValueError('expected 1 to 16 terms')
        poly={}
        src=[]
        for term in row:
            c,*k=vector(term,n+2)
            if any(type(v)!=int or v<0 for v in k) or sum(k)>3:
                raise ValueError('expected nonnegative powers of total degree at most three')
            c=rational(c)
            poly[tuple(k)]=poly.get(tuple(k),Q(0))+c
            src.append('*'.join([f'({c})']+[f'{v}^{e}' for v,e in zip(variables.split(),k)]))
        terms.append({k:v for k,v in poly.items() if v})
        funcs.append(f'def f{i} (p {"x" if n==1 else "x y"} : ℝ) := '+' + '.join(src))
    if n==1:
        mode=2 if (2,0) in terms[0] else 3
        a=terms[0].get((1,1),0)
        b=-terms[0].get((mode,0),0)
        expected=[{(1,1):a,(mode,0):-b}]
        cls,lemma=('TC','transcritical') if mode==2 else ('PF','pitchfork')
        forms=[f'fun p x : ℝ => ({a})*p*x-({b})*x^{mode}']
    else:
        a=terms[0].get((1,0,1),0)
        b=-terms[0].get((3,0,0),0)
        expected=[{(1,0,1):a,(0,1,0):-1,(3,0,0):-b,(1,2,0):-b},
                  {(0,1,1):a,(1,0,0):1,(2,1,0):-b,(0,3,0):-b}]
        cls,lemma='Hopf','hopf'
        forms=[f'fun p x y : ℝ => ({a})*p*x-y-({b})*(x^2+y^2)*x',
               f'fun p x y : ℝ => x+({a})*p*y-({b})*(x^2+y^2)*y']
    if a<=0 or b<=0 or expected!=terms:
        raise ValueError('not one of the supported positive-scale normal forms')
    lines=['import LeanCAP.NormalForms','open LeanCAP.NormalForms','namespace GlobalCheck',
           'noncomputable section',*funcs]
    for i,f in enumerate(forms):
        lines.extend([f'theorem identity{i} : f{i} = ({f}) := by',
                      '  funext p x'+(' y' if n==2 else '')+f'; unfold f{i}; ring'])
    da,db=map(rational,vector(d.get('tolerance',['0','0']),2))
    if not (0<=da<a and 0<=db<b):
        raise ValueError('the entire coefficient box must be positive')
    generic=' '.join('('+f.replace(f'({a})*p','u*p').replace(f'({b})*','v*')+')' for f in forms)
    terms='f0 f1' if n==2 else 'f0'
    body=generic
    lines.extend([f'theorem nominal : {cls} {terms} ({a}) ({b}) := by',
                  '  rw ['+', '.join(f'identity{i}' for i in range(n))+']',
                  f'  exact {lemma} _ _ (by norm_num) (by norm_num)',
                  f'def Robust : Prop := ∀ u v : ℝ, ({a-da}) ≤ u → u ≤ ({a+da}) →',
                  f'  ({b-db}) ≤ v → v ≤ ({b+db}) → {cls} {body} u v',
                  f'theorem result : {cls} {terms} ({a}) ({b}) ∧ Robust := by',
                  '  refine ⟨nominal, ?_⟩','  intro u v hu _ hv _',
                  f'  exact {lemma} u v (by linarith) (by linarith)',
                  '#print axioms result','end','end GlobalCheck',''])
    return '\n'.join(lines),dict(claim=lemma,a=str(a),b=str(b),critical_parameter='0',box=[[str(a-da),str(a+da)],[str(b-db),str(b+db)]])


def generate(text):
    import json
    from classify import strict
    from spectrum import proposal
    d=json.loads(text,object_pairs_hook=strict)
    if type(d) is not dict:
        raise ValueError('object required')
    if d.get("schema")=="leancap.cubic-box/1":
        return cubic_box(d)
    if d.get('schema')=='leancap.normal/1':
        return family(d)
    if d.get('schema')=='leancap.spectrum/1':
        return proposal(text)
    if d.get('schema')=='leancap.enclose/1' and 'exact' in d:
        exact=d.pop('exact')
        if type(exact) is not bool:
            raise ValueError('exact must be a boolean')
        return enclosure(json.dumps(d),exact)
    return enclosure(text)


def cubic_box(d):
    from spectrum import rational,vector
    if set(d)!={'schema','coefficients'}:
        raise ValueError('expected three rational coefficient intervals')
    box=[list(map(rational,vector(z,2))) for z in vector(d['coefficients'],3)]
    if any(l>u for l,u in box):
        raise ValueError('reversed interval')
    (a,A),(b,B),(c,C)=box
    if min(a,b,c)>0 and C<a*b:
        claim='Stable'
        proof=f'exact cubicBox ha hb hc hC (by norm_num) (by norm_num) (by norm_num) (by norm_num)'
    elif C<0:
        claim='Growing'
        proof='exact cubicGrowth hC (by norm_num)'
    elif A<0 or B<0 or c>A*B:
        # A quiet cubic needs nonnegative x,y,z and z <= x*y.
        claim='Growing'
        if A<0:
            contradiction=f'exact (show ({A}:ℝ) < 0 by norm_num).not_ge (hx.trans _hA)'
        elif B<0:
            contradiction=f'exact (show ({B}:ℝ) < 0 by norm_num).not_ge (hy.trans _hB)'
        else:
            contradiction=f"""have upper := mul_le_mul _hA _hB hy (hx.trans _hA)
  exact (show ({A}:ℝ)*({B}) < ({c}) by norm_num).not_ge (hc.trans (hz.trans upper))"""
        proof=f"""apply growth
  intro h
  obtain ⟨hx,hy,_,hz⟩ := (hurwitz x y z).mp h
  {contradiction}"""
    elif min(a,b,c)>=0 and C<=a*b:
        claim='Quiet'
        proof=f"""apply (hurwitz x y z).mpr
  have px : 0 ≤ x := le_trans (by norm_num) ha
  have py : 0 ≤ y := le_trans (by norm_num) hb
  refine ⟨px,py,le_trans (by norm_num) hc,?_⟩
  exact hC.trans (le_trans (by norm_num : ({C}:ℝ) ≤ ({a})*({b})) (mul_le_mul ha hb (by norm_num) px))"""
    else:
        raise ValueError('inconclusive cubic coefficient intervals')
    src=f"""import LeanCAP.Robust
open LeanCAP.Spectral LeanCAP.Robust
namespace GlobalCheck
theorem result (x y z : ℝ) (ha : ({a}) ≤ x) (_hA : x ≤ ({A}))
    (hb : ({b}) ≤ y) (_hB : y ≤ ({B})) (hc : ({c}) ≤ z) (hC : z ≤ ({C})) :
    {claim} (cubic x y z) := by
  {proof}
#print axioms result
end GlobalCheck
"""
    return src,dict(claim=claim,coefficients=d['coefficients'])
