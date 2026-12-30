"""Search for polynomial identities proving an exact scalar presentation."""
import sympy as sp
from piecewise import X,read,expr,solve

Y=sp.Symbol('y')

def parse(row):
    if type(row)!=list or not 1<=len(row)<=15:
        raise ValueError("expected a nonempty sparse polynomial of at most 15 terms")
    f=0
    for term in row:
        if type(term)!=list or len(term)!=3:
            raise ValueError("terms must be [coefficient,xExponent,yExponent]")
        c,i,j=term
        if type(i)!=int or type(j)!=int or min(i,j)<0 or i+j>4:
            raise ValueError("nonnegative exponents of total degree at most four required")
        f+=read(c)*X**i*Y**j
    if f==0:
        raise ValueError("zero equation")
    return sp.Poly(f,X,Y,domain=sp.QQ)

def identity(f,k,target):
    """Find U,V with target = U*f + V*k over QQ by exact linear algebra."""
    d=sp.Poly(target,X,Y,domain=sp.QQ)
    for degree in range(max(0,d.total_degree()),10):
        mono=[(i,s-i) for s in range(degree+1) for i in range(s+1)]
        cols=[(p,i,j) for p in (f,k) for i,j in mono if i+j+p.total_degree()<=degree]
        if not cols:continue
        mat=sp.Matrix([[p.nth(a-i,b-j) if a>=i and b>=j else 0 for p,i,j in cols]
                       for a,b in mono])
        try:
            coeff,params=mat.gauss_jordan_solve(sp.Matrix([d.nth(a,b) for a,b in mono]))
        except ValueError:
            continue
        coeff=coeff.subs({p:0 for p in params})
        return tuple(sp.Poly(sum(v*X**i*Y**j for (p,i,j),v in zip(cols,coeff) if p is q),
                             X,Y,domain=sp.QQ) for q in (f,k))
    raise ValueError("identity degree budget exhausted")

def present(f,k):
    # In transformed coordinates X stands for the projection x + s*y.
    for s in (0,1,-1,2,-2,3,-3,4,-4):
        rows=[q.as_expr().subs(X,X-s*Y) for q in (f,k)]
        basis=sp.groebner(rows,Y,X,order='lex',domain=sp.QQ)
        if list(basis)==[1]:
            g,h=sp.Poly(1,X,domain=sp.QQ),sp.Poly(0,X,domain=sp.QQ)
        else:
            if not basis.is_zero_dimensional:
                raise ValueError("no zero-dimensional polynomial presentation")
            if len(basis)!=2 or sp.diff(basis[0],Y)!=1 or basis[1].has(Y):
                continue
            g=sp.Poly(basis[1],X,domain=sp.QQ)
            h=sp.Poly(Y-basis[0],X,domain=sp.QQ)
        if g.degree()>6 or h.degree()>5:
            continue
        u=X+s*Y
        try:
            forward=[identity(f,k,q) for q in (g.as_expr().subs(X,u),Y-h.as_expr().subs(X,u))]
        except ValueError:
            continue
        back=[sp.Poly(row.subs(Y,h.as_expr()),X,domain=sp.QQ).exquo(g) for row in rows]
        return s,g,h,forward,back
    raise ValueError("no supported projection within degree and identity budgets")

def xy(f):
    return '('+' + '.join(f'({v})*x^{i}*y^{j}' for (i,j),v in f.terms())+')'

def outside(g,side,B):
    shifted=sp.Poly(g.as_expr().subs(X,side*(X+B)),X)
    sign=sp.sign(shifted.LC())
    if any(c<0 for c in (sign*shifted).all_coeffs()):
        return None
    gap=f"(x-({B}))" if side>0 else f"(-({B})-x)"
    poly=expr(sign*shifted,gap)
    return f"""  intro x l e
  have hp : 0 < {gap} := by linarith
  have he : {expr(g)} = 0 := by simpa [holds] using e
  have eqn : ({poly} : ℝ) = ({sign})*{expr(g)} := by ring
  have w : 0 < ({poly} : ℝ) := by positivity
  linarith"""

def generate(d):
    if set(d)-{'box'}!={'schema','equations'} or type(d['equations'])!=list or len(d['equations'])!=2:
        raise ValueError("expected exactly two equations")
    f,k=map(parse,d['equations'])
    s,g,h,fw,bw=present(f,k)
    B=1
    while B<=2**30:
        l,r=outside(g,-1,B),outside(g,1,B)
        if l and r:break
        B*=2
    else:raise ValueError("tail bound exceeded")
    constraints=[]
    if "box" in d:
        box=d["box"]
        if type(box)!=list or len(box)!=4:
            raise ValueError("box must be [xmin,xmax,ymin,ymax]")
        xl,xu,yl,yu=map(read,box)
        if xl>xu or yl>yu:
            raise ValueError("reversed box")
        y=h.as_expr()
        x=X-s*y
        constraints=[sp.Poly(r,X,domain=sp.QQ) for r in (x-xl,xu-x,y-yl,yu-y)]
    source,info=solve(dict(schema="leancap.pieces/1",level="0",cuts=[str(-B),str(B)],
                           pieces=[dict(num=[str(v) for v in reversed(g.all_coeffs())],den=["1"])]),constraints)
    source=source.split('#print axioms')[0].replace("import LeanCAP.Classification","import LeanCAP.Elimination").replace("theorem result :","theorem scalarCount :")
    bridge=f"""
open LeanCAP.Elimination
def model (x y : ℝ) : Prop := {xy(f)} = 0 ∧ {xy(k)} = 0
def projection (z : ℝ × ℝ) : ℝ := z.1 + ({s})*z.2
noncomputable def recoverY (x : ℝ) : ℝ := {expr(h)}
noncomputable def liftPoint (t : ℝ) := (t - ({s})*recoverY t, recoverY t)
theorem section_eq (t : ℝ) : projection (liftPoint t) = t := by
  unfold projection liftPoint
  dsimp
  ring
theorem equivalence (z : ℝ × ℝ) :
    model z.1 z.2 ↔ holds (projection z) ∧ z = liftPoint (projection z) := by
  constructor
  · rcases z with ⟨x,y⟩
    change model x y → _
    rintro ⟨f,k⟩
    let t := projection (x,y)
    have root : {expr(g,"t")} = 0 := by
      refine consequence (u := {xy(fw[0][0])}) (v := {xy(fw[0][1])}) ?_ f k
      dsimp [t,projection]
      ring
    have yval : y - recoverY t = 0 := by
      refine consequence (u := {xy(fw[1][0])}) (v := {xy(fw[1][1])}) ?_ f k
      dsimp [t,projection,recoverY]
      ring
    change holds t ∧ (x,y) = liftPoint t
    refine ⟨by simpa [holds] using root, ?_⟩
    have hy := sub_eq_zero.mp yval
    unfold liftPoint
    rw [← hy]
    dsimp [t,projection]
    ring_nf
  · rintro ⟨e,hz⟩
    suffices hh : ∀ t, holds t → model (liftPoint t).1 (liftPoint t).2 by
      exact hz.symm ▸ hh (projection z) e
    intro t ht
    have he : {expr(g,"t")} = 0 := by simpa [holds] using ht
    unfold model
    constructor
    · trans {expr(bw[0],"t")} * {expr(g,"t")}
      · dsimp [liftPoint,recoverY]
        ring
      rw [he,mul_zero]
    · trans {expr(bw[1],"t")} * {expr(g,"t")}
      · dsimp [liftPoint,recoverY]
        ring
      rw [he,mul_zero]

theorem leftBound : ∀ x : ℝ, x < (-{B}) → holds x → False := by
{l}
theorem rightBound : ∀ x : ℝ, ({B}) < x → holds x → False := by
{r}

"""
    if constraints:
        bridge=bridge.replace("holds","scalarRoot")
        final=f"""
def region (z : ℝ × ℝ) : Prop :=
  ({xl}) ≤ z.1 ∧ z.1 ≤ ({xu}) ∧ ({yl}) ≤ z.2 ∧ z.2 ≤ ({yu})

theorem selection (t : ℝ) : holds t ↔ scalarRoot t ∧ region (liftPoint t) := by
  simp only [holds,scalarRoot,region,liftPoint,recoverY]
  constructor <;> rintro ⟨h,a,b,c,d⟩ <;>
    exact ⟨h, by linarith only [a], by linarith only [b], by linarith only [c], by linarith only [d]⟩

theorem result : {{z : ℝ × ℝ | model z.1 z.2 ∧ region z}}.encard = {info["count"]} := by
  exact (restricted (α := ℝ × ℝ) (a := (-{B})) (b := {B})
    (fun z : ℝ × ℝ => model z.1 z.2) region scalarRoot holds projection liftPoint section_eq
    equivalence selection leftBound rightBound).trans scalarCount
"""
    else:
        final=f"""
theorem result : {{z : ℝ × ℝ | model z.1 z.2}}.encard = {info["count"]} := by
  exact (transfer (α := ℝ × ℝ) (a := (-{B})) (b := {B}) (fun z : ℝ × ℝ => model z.1 z.2) holds projection liftPoint section_eq
    equivalence leftBound rightBound).trans scalarCount
"""
    src=source+bridge+final+"#print axioms result\nend GlobalCheck\n"
    info.pop("level")
    info.update(domain=d.get("box","all real pairs"),projection_y_coefficient=s,projection_bound=B)
    return src,info
