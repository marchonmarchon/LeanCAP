"""Untrusted interval witnesses. All decisions are replayed by Lean."""
from fractions import Fraction as F
import re


def parse(raw):
    if len(raw)>8192 or not all(re.fullmatch(r'I|x|c|:|[+*/]|-?[0-9]{1,10}',w) for w in raw.split(' ')):
        raise ValueError('Expected exact single-spaced interval tokens')
    head,body=raw.split(' : ')
    tag,d,*xs=head.split()
    n=int(d)
    if tag!='I' or not 1<=n<=10 or len(xs)!=4*n:
        raise ValueError('Supply one pair of bounds per coordinate')
    def rat(a,b):
        if int(b)<=0: raise ValueError('Positive denominator required')
        return F(int(a),int(b))
    q=[rat(a,b) for a,b in zip(xs[::2],xs[1::2])]
    boxes=list(zip(q[::2],q[1::2]))
    if any(a>b for a,b in boxes): raise ValueError('Reversed box')
    stack=[]
    ts=iter(body.split())
    for t in ts:
        if t=='x':
            i=int(next(ts,''))-1
            if not 0<=i<n: raise ValueError('Bad variable')
            stack.append(('x',i))
        elif t=='c': stack.append(('c',rat(next(ts,''),next(ts,''))))
        elif t in ('+','*','/') and len(stack)>=2:
            y=stack.pop()
            x=stack.pop()
            stack.append(('*',x,('inv',y)) if t=='/' else (t,x,y))
        else: raise ValueError('Malformed postfix expression')
    if len(stack)!=1: raise ValueError('Supply one scalar expression')
    return boxes,stack[0]


def number(q): return f'(({q.numerator} : ℚ)/{q.denominator})'
def box(b): return '⟨'+number(b[0])+','+number(b[1])+'⟩'
def term(e):
    op,a,*rest=e
    if op=='x': return f'(.x {a})'
    if op=='c': return f'(.c {number(a)})'
    if op=='inv': return f'(.inv {term(a)})'
    return f"(.{'add' if op=='+' else 'mul'} {term(a)} {term(rest[0])})"


def plus(a,b): return a[0]+b[0],a[1]+b[1]
def times(a,b):
    p=[x*y for x in a for y in b]
    return min(p),max(p)
def avoids(a): return a[0]>0 or a[1]<0
def con(x): return F(x),F(x)


def estimate(e,boxes):
    op,a,*rest=e
    if op=='x': return boxes[a],con(1)
    if op=='c': return con(a),con(0)
    u,i=estimate(a,boxes)
    if op=='inv':
        if not avoids(u): raise ValueError('Denominator enclosure contains zero')
        v=1/u[1],1/u[0]
        return v,times(times(con(-1),times(v,v)),i)
    v,j=estimate(rest[0],boxes)
    if op=='+': return plus(u,v),plus(i,j)
    return times(u,v),plus(times(u,j),times(v,i))


def search(e,b,roots,budget,depth=0):
    budget[0]-=1
    if budget[0]<0 or depth>44:
        raise ValueError('Subdivision budget exhausted. Domain or root count unresolved')
    if e[0]=='*' and e[1]==e[2]:
        return f'(.square {term(e[1])} {search(e[1],b,roots,budget,depth+1)})'
    l,r=b
    try:
        u,i=estimate(e,[b])
    except ValueError:
        u=i=con(0)
    if avoids(u): return '.skip'
    if avoids(i):
        def value(x): return estimate(e,[con(x)])[0][0]
        a,c=value(l),value(r)
        if a*c<=0:
            for _ in range(10):
                if a==0: r=l; break
                if c==0: l=r; break
                m=(l+r)/2
                z=value(m)
                if z==0: l=r=m; break
                if z*a<0: r,c=m,z
                else: l,a=m,z
            roots.append((l,r))
            return f'(.one {box((l,r))})'
    if l==r: raise ValueError('Unresolved singleton')
    for k in range(2,10):
        m=l+(r-l)/k
        try:
            if avoids(estimate(e,[con(m)])[0]): break
        except ValueError: pass
    else: raise ValueError('No usable split')
    left=search(e,(l,m),roots,budget,depth+1)
    right=search(e,(m,r),roots,budget,depth+1)
    return f'(.cut {number(m)} {left} {right})'


def claim(n,label):
    if label=='enclosed': return f'Trusted.Enclosure.Enclosed {n} (Trusted.RatField.renderWords boxWords) answer'
    if label=='isolated' and n==1: return 'Trusted.Enclosure.Isolated (Trusted.RatField.renderWords boxWords) answers'
    raise ValueError('Isolation requires one state')



def reduction(e):
    """Propose two divisibility identities for a polynomial with optional unit divisors."""
    import sympy as sp
    x=sp.Symbol('x')
    def polynomial(t):
        if t[0]=='inv':
            if t[1] != ('c', F(1)): raise ValueError('Only a literal unit divisor is admitted')
            return sp.Poly(1,x,domain=sp.QQ)
        if t[0]=='x': return sp.Poly(x,x,domain=sp.QQ)
        if t[0]=='c': return sp.Poly(t[1],x,domain=sp.QQ)
        a,b=polynomial(t[1]),polynomial(t[2])
        return a+b if t[0]=='+' else a*b
    def horner(p):
        cs=[F(int(q.p),int(q.q)) for q in p.all_coeffs()]
        t=('c',cs[0])
        for v in cs[1:]:
            t=('*',t,('x',0))
            if v: t=('+',t,('c',v))
        return t
    p=polynomial(e)
    if p.is_zero or not 1<=p.degree()<=16: raise ValueError('No finite reduction within budget')
    q=p.sqf_part()
    if q.degree()==p.degree():
        # Keep the original domain and prove both identities in Lean.
        if p.degree()!=2: raise ValueError('No quadratic reduction')
        scale,factors=p.factor_list()
        if len(factors)!=2:raise ValueError('No rational split')
        a,b=(horner(f) for f,_ in factors)
        val=F(scale)
        return ('*',a,b),('c',val),('c',1/val),1
    m=max(k for _,k in p.sqf_list()[1])
    if m*q.degree()>32: raise ValueError('Divisibility witness exceeds budget')
    return horner(q),horner(p.exquo(q)),horner((q**m).exquo(p)),m


def reduced_proof(b,red):
    q,d,r,m=red
    return [f'def reduced : Scalar := {term(q)}',
            f'def quotientA : Scalar := {term(d)}',
            f'def quotientB : Scalar := {term(r)}',
            f'def sourceBox : Box := {box(b)}',
            f"""theorem sameZeros (x : ℝ) : f formula x = 0 ↔ f reduced x = 0 := by
  have first : f formula x = f reduced x * f quotientA x := by
    simp [f, formula, reduced, quotientA, Trusted.RatField.eval, line]
    <;> ring
  have second : f reduced x ^ {m} = f formula x * f quotientB x := by
    simp [f, formula, reduced, quotientB, Trusted.RatField.eval, line]
    <;> ring
  constructor
  · intro h
    rw [h,zero_mul] at second
    exact (pow_eq_zero_iff (by decide : ({m} : ℕ) ≠ 0)).mp second
  · intro h
    rw [first,h,zero_mul]

theorem originalCover : Covers formula sourceBox answers := by
  have validSource : ok sourceBox formula = true := by decide +kernel
  have cv : Covers reduced sourceBox (results witness) :=
    coverage reduced witness (by decide +kernel)
  rw [show results witness = answers by decide +kernel] at cv
  constructor
  · intro t ht
    have d := rangeOK _ _ validSource (line t) (fun _ => ht)
    exact ⟨d.1,fun z => (cv.1 t ht).2 ((sameZeros t).mp z)⟩
  · intro a ha
    simp only [sameZeros]
    exact cv.2 a ha"""]


def propose(raw,label):
    boxes,e=parse(raw)
    n=len(boxes)
    goal=claim(n,label)
    words='['+','.join('['+','.join(map(repr,x))+']' for x in raw.split(' '))+']'
    sides='['+','.join(map(box,boxes))+']'
    dec=' (by decide +kernel)'
    lines=['set_option maxRecDepth 16384','set_option maxHeartbeats 16000000','open Trusted.Enclosure',
           f'def boxWords : List Trusted.Batch.Word := {words}',
           f'def formula : Trusted.RatField.Expr {n} := {term(e)}',
           f'theorem parseBox : readRaw {n} (Trusted.RatField.renderWords boxWords) = some ({sides},formula) := by',
           '  exact readOK boxWords'+dec*2+f' ({sides},formula)'+dec]
    if label=='enclosed':
        out=[estimate(e,boxes)[0]]
        lines+=[f'def answer : Box := {box(out[0])}','def answers : List Box := [answer]']
        proof=f'enclose _ ({sides},formula) answer parseBox'+dec*3
    else:
        out=[]
        red=None
        try:
            tree=search(e,boxes[0],out,[383])
        except ValueError as original:
            try: red=reduction(e)
            except ValueError: raise original
            out=[]
            tree=search(red[0],boxes[0],out,[383])
        if any(a[1]>=b[0] for a,b in zip(out,out[1:])): raise ValueError('Unseparated brackets')
        lines+=['def answers : List Box := ['+','.join(map(box,out))+']',f'def witness : Tree := {tree}']
        proof=f'isolate _ {box(boxes[0])} formula answers witness parseBox'+dec*4
        if red:
            lines+=reduced_proof(boxes[0],red)
            proof='⟨sourceBox,formula,parseBox,by decide +kernel,by decide +kernel,originalCover⟩'
    lines += [f'theorem explicit_model : {goal} := by','  exact '+proof,'#print axioms explicit_model',
              '#eval IO.println ("MODEL " ++ Trusted.RatField.renderWords boxWords)',
              '#eval IO.println ("BOXES " ++ toString answers.length ++ " " ++ String.intercalate " ; " (answers.map showBox))']
    return '\n'.join(lines)+'\n',[[str(q) for q in b] for b in out]


def rendered(out):
    return 'BOXES '+str(len(out))+' '+' ; '.join(' '.join(f'{F(q).numerator} {F(q).denominator}' for q in b) for b in out)
