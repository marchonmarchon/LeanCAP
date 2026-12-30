"""Rational Bernstein subdivision and algebraic inverse certificates."""
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt
import re
from audit170 import require


def q(x):
    require(type(x) is str and re.fullmatch(r'-?[0-9]{1,10}(?:\.[0-9]{1,10}|/[1-9][0-9]{0,9})?',x),'expected rational string')
    return Q(x)


def lit(v):
    return f'({v}:ℝ)'


def poly(raw,n):
    require(type(raw) is list and 1<=len(raw)<=16,'expected 1 to 16 monomials')
    d={}
    for t in raw:
        require(type(t) is list and len(t)==n+1,'monomial dimension')
        c,*k=t
        require(all(type(e) is int and e>=0 for e in k) and sum(k)<=4,'degree above four')
        d[tuple(k)]=d.get(tuple(k),Q())+q(c)
    return d


def plus(a,b,scale=1):
    c=a.copy()
    for k,v in b.items():
        c[k]=c.get(k,Q())+v*scale
    return {k:v for k,v in c.items() if v}


def mul(xs):
    p=Q(1)
    for x in xs: p*=x
    return p


def value(p,x):
    return sum((a*mul(v**j for v,j in zip(x,k)) for k,a in p.items()),Q())


def expr(p):
    return ' + '.join(lit(a)+''.join(f'*x{i}^{j}' for i,j in enumerate(k) if j)
                      for k,a in p.items() if a) or lit(0)


def bernstein(p,box):
    # Homogenize each variable in u=x-l, v=h-x. Then x=(h*u+l*v)/(h-l).
    deg=tuple(max((k[i] for k in p),default=0) for i in range(len(box)))
    out={}
    for k,a in p.items():
        factors=[]
        for j,m,(l,h) in zip(k,deg,box):
            factors.append([sum(comb(j,t)*h**t*l**(j-t)*comb(m-j,i-t)
                          for t in range(max(0,i-m+j),min(i,j)+1))/(h-l)**m
                          for i in range(m+1)])
        for idx in product(*(range(m+1) for m in deg)):
            out[idx]=out.get(idx,Q())+a*mul(f[i] for f,i in zip(factors,idx))
    return deg,out


def enclosure(p,box):
    deg,d=bernstein(p,box)
    v=[a*mul((h-l)**m/comb(m,i) for (l,h),m,i in zip(box,deg,k)) for k,a in d.items()]
    return (min(v),max(v)) if v else (Q(),Q())


def positive(p,box,strict=False):
    deg,d=bernstein(p,box)
    terms=[]
    # Subtract a positive constant first for strict inequalities.
    if strict:
        c=enclosure(p,box)[0]/2
        require(c>0,'unproved strict margin')
        terms.append(lit(c))
        deg,d=bernstein(plus(p,{(0,)*len(box):c},-1),box)
    for k,a in d.items():
        require(a>=0,'negative Bernstein coefficient')
        if a:
            s=lit(a)
            for i,((l,h),m,j) in enumerate(zip(box,deg,k)):
                if j: s+=f'*(x{i}-{lit(l)})^{j}'
                if m-j: s+=f'*({lit(h)}-x{i})^{m-j}'
            terms.append(s)
    rhs=' + '.join(terms) or lit(0)
    if not terms: return 'norm_num'
    return f'rw [show {expr(p)} = {rhs} by ring]; positivity'


def boxprops(box):
    return [s for i,(l,h) in enumerate(box) for s in (f'{lit(l)} ≤ x{i}',f'x{i} ≤ {lit(h)}')]


def signs(box):
    return [s for i,(l,h) in enumerate(box) for s in (
        f'have lo{i} : 0 ≤ x{i}-{lit(l)} := by linarith',
        f'have hi{i} : 0 ≤ {lit(h)}-x{i} := by linarith')]


def vector(x):
    return ' '.join(map(lit,x))


def prepare(d):
    require(set(d)=={'schema','source','vary','bands','depth'} and type(d['source']) is str and
            d['source'].strip(),'bad nonlinear input')
    v=d['vary']
    require(type(v) is dict and 1<=len(v)<=3,'one to three variables')
    require(type(d['depth']) is int and 0<=d['depth']<=10,'depth 0 to 10')
    n=len(v)
    zero=(0,)*n
    box=[]
    base=[]
    obj={}
    for i,(name,row) in enumerate(v.items()):
        require(re.fullmatch('[A-Za-z][A-Za-z0-9_]{0,30}',name) and type(row) is list and len(row)==4,'bad variable')
        a,l,h,w=map(q,row)
        require(l<h and w>0,'positive width and weight required')
        box.append((l,h))
        base.append(a)
        for e,c in enumerate([a*a,-2*a,Q(1)]):
            k=tuple(e if j==i else 0 for j in range(n))
            obj[k]=obj.get(k,Q())+w*w*c
    require(type(d['bands']) is list and 1<=len(d['bands'])<=5,'one to five bands')
    guards=[]
    ratios=[]
    for band in d['bands']:
        require(type(band) is dict and set(band)=={'lo','hi','num','den'},'invalid band')
        l,h=q(band['lo']),q(band['hi'])
        require(l<=h,'reversed band')
        a,b=poly(band['num'],n),poly(band['den'],n)
        require(enclosure(b,box)[0]>0,'denominator not proved positive on domain')
        ratios.append((a,b,l,h))
        guards.extend([plus(a,b,-l),plus({k:h*c for k,c in b.items()},a,-1)])
    return box,base,obj,guards,ratios


def search(box,base,obj,guards,depth):
    leaves=[]
    points=set()
    interiors=[]
    def visit(b,k):
        bounds=[enclosure(p,b) for p in guards]
        for i,(_,hi) in enumerate(bounds):
            if hi<0:
                leaves.append((b,i))
                return len(leaves)-1
        for x in list(product(*b))+[tuple((l+h)/2 for l,h in b),
                tuple(max(l,min(h,v)) for (l,h),v in zip(b,base))]:
            if all(value(g,x)>=0 for g in guards): points.add(x)
        inside=all(l>=0 for l,_ in bounds)
        if inside: interiors.append(b)
        if inside or k==depth:
            leaves.append((b,None))
            return len(leaves)-1
        j=k%len(b)
        l,h=b[j]
        mid=(l+h)/2
        return (j,mid,visit(b[:j]+[(l,mid)]+b[j+1:],k+1),
                visit(b[:j]+[(mid,h)]+b[j+1:],k+1))
    tree=visit(box,0)
    require(len(leaves)<=96,'proof budget exceeded; reduce depth')
    usable=[b for b,i in leaves if i is None]
    if usable and not points:
        raise ValueError('inconclusive subdivision; no witness or complete exclusion')
    best=min(points,key=lambda x:(value(obj,x),x)) if points else None
    if best is not None:
        goal=tuple(max(l,min(h,v)) for (l,h),v in zip(box,base))
        start=best
        for _ in range(20):
            mid=tuple((a+b)/2 for a,b in zip(goal,best))
            if all(value(g,mid)>=0 for g in guards): best=mid
            else: goal=mid
        points.add(start)
    lower=min((value(obj,[max(l,min(h,v)) for (l,h),v in zip(b,base)]) for b in usable),default=None)
    return leaves,tree,best,lower,interiors,next((x for x in sorted(points) if x!=best),None)


def dual_bound(obj,guards,n,lb):
    """Complete squares in cost minus a nonnegative multiplier times a guard."""
    def power(i,j=None):
        return tuple(int(i==h)+int(j==h) for h in range(n))
    zero=(0,)*n
    winner=None
    for index,g in enumerate(guards):
        if any(sum(k)>2 for k in g): continue
        factors={Q(j,4) for j in range(1,33)}
        factors.update(obj.get(k,0)/c for k,c in g.items() if sum(k)==2 and c>0)
        for factor in sorted(factors):
            if factor<=0: continue
            work=plus(obj,g,-factor)
            squares=[]
            for i in range(n):
                a=work.get(power(i,i),Q())
                if a<=0: continue
                line={power(i):Q(1),zero:work.get(power(i),Q())/(2*a)}
                for j in range(i+1,n):
                    line[power(j)]=work.get(power(i,j),Q())/(2*a)
                for u,c in line.items():
                    for v,e in line.items():
                        k=tuple(x+y for x,y in zip(u,v))
                        work[k]=work.get(k,Q())-a*c*e
                squares.append(line)
            b=work.get(zero,Q())
            if all(k==zero or not v for k,v in work.items()) and b>lb:
                lb=b
                winner=(index,factor,squares,b)
    return winner


def subdivision(d):
    box,base,obj,guards,ratios=prepare(d)
    leaves,tree,best,lb,interiors,alt=search(box,base,obj,guards,d['depth'])
    n=len(box)
    names=' '.join(f'x{i}' for i in range(n))
    decl=f'({names} : ℝ)'
    dom=boxprops(box)
    conj=' ∧ '.join
    fits=conj(dom+['0 ≤ '+expr(g) for g in guards])
    rhs=dom+[s for a,b,l,h in ratios for s in
        (f'{lit(l)} ≤ ({expr(a)})/({expr(b)})',f'({expr(a)})/({expr(b)}) ≤ {lit(h)}')]
    L=['import LeanCAP.Spectral','namespace GlobalCheck','noncomputable section',
       'set_option maxHeartbeats 6000000',f'def fits {decl} : Prop := {fits}',
       f'def cost {decl} : ℝ := {expr(obj)}',
       f'theorem rationalTarget {decl} : fits {names} ↔ ({conj(rhs)}) := by',
       '  unfold fits','  constructor']
    hs=[f'h{i}' for i in range(len(rhs))]
    unpack='obtain ⟨'+', '.join(hs)+'⟩ := h'
    refine='refine ⟨'+', '.join(hs[:2*n]+['?_']*len(guards))+'⟩'
    for direction in ('mpr','mp'):
        L+=['  · intro h','    '+unpack]+['    '+s for s in signs(box)]
        for j,(_,b,_,_) in enumerate(ratios):
            L.append(f'    have d{j} : 0 < {expr(b)} := by '+positive(b,box,True))
        L+=['    '+refine]
        for i,h in enumerate(hs[2*n:]):
            lem=('le_div_iff₀' if i%2==0 else 'div_le_iff₀')+f' d{i//2}'
            if direction=='mpr': L.append(f'    · apply ({lem}).mpr; linarith only [{h}]')
            else: L.append(f'    · linarith only [({lem}).mp {h}]')
    r={'parameters':list(d['vary']),'leaves':len(leaves)}
    if best is not None:
        ub=value(obj,best)
        L+=[f'theorem feasible : fits {vector(best)} := by norm_num [fits]',
            f'theorem attained : cost {vector(best)} = {lit(ub)} := by norm_num [cost]']
        r.update(outcome='feasible',candidate=list(map(str,best)),lower=str(lb),upper=str(ub),
                 gap=str(ub-lb),identifiability='unresolved')
        if alt:
            j=next(j for j in range(n) if best[j]!=alt[j])
            L.append(f'theorem alternative : fits {vector(alt)} ∧ {lit(alt[j])} ≠ {lit(best[j])} := by norm_num [fits]')
            r.update(alternative=list(map(str,alt)),identifiability='multiple')
        if interiors:
            b=max(interiors,key=lambda b:mul(h-l for l,h in b))
            r['robust_box']=[[str(l),str(h)] for l,h in b]
            L+=[f'theorem robust {decl} (e : {conj(boxprops(b))}) : fits {names} := by',
                '  obtain ⟨'+', '.join(hs[:2*n])+'⟩ := e','  unfold fits']
            L+=['  '+s for s in signs(b)]
            L+=['  refine ⟨'+', '.join(['?_']*len(rhs))+'⟩']+['  · linarith']*(2*n)
            L+=['  · '+positive(g,b) for g in guards]
    else: r['outcome']='impossible'
    claim='False' if best is None else f'{lit(lb)} ≤ cost {names}'
    for i,(b,reject) in enumerate(leaves):
        L += [f'theorem leaf{i} {decl} (h : fits {names}) (e : {conj(boxprops(b))}) : {claim} := by',
              '  obtain ⟨'+', '.join('e'+str(j) for j in range(2*n))+'⟩ := e']
        if reject is not None:
            neg={k:-v for k,v in guards[reject].items()}
            L+=['  unfold fits at h','  '+unpack]+['  '+s for s in signs(b)]
            L+=[f'  have hn : 0 < {expr(neg)} := by '+positive(neg,b,True),
                f'  linarith only [hn,h{2*n+reject}]']
        else:
            L.append('  unfold cost')
            for j,((l,h),a) in enumerate(zip(b,base)):
                nearest=max(l,min(h,a))
                L.append(f'  have g{j} : {lit((nearest-a)**2)} ≤ (x{j}-{lit(a)})^2 := by')
                if l<=a<=h: L.append(f'    exact sq_nonneg _')
                else:
                    witness=l if a<l else h
                    L.append(f'    nlinarith [sq_nonneg (x{j}-{lit(witness)})]')
            L.append('  ring_nf at * <;> linarith')
    L+=[f'theorem result {decl} (h : fits {names}) : {claim} := by','  have raw := h',
        '  unfold fits at h','  '+unpack]
    def split(node,indent='  '):
        if isinstance(node,int):
            L.append(indent+f'apply leaf{node} {names} raw')
            L.append(indent+'refine ⟨'+', '.join(['?_']*(2*n))+'⟩ <;> linarith')
        else:
            j,m,left,right=node
            L.append(indent+f'rcases le_total x{j} {lit(m)} with hh|hh')
            for child in (left,right):
                L.append(indent+'·')
                split(child,indent+'  ')
    split(tree)
    if best is not None:
        dual=dual_bound(obj,guards,n,lb)
        if dual:
            idx,factor,squares,bound=dual
            require(bound<=ub,'invalid dual bound')
            L += [f'theorem sharpened {decl} (h : fits {names}) : {lit(bound)} ≤ cost {names} := by',
                  '  unfold fits at h','  '+unpack,'  unfold cost']
            for i,line in enumerate(squares):
                L.append(f'  have s{i} := sq_nonneg ({expr(line)})')
            L.append('  ring_nf at * <;> linarith only ['+', '.join([f'h{2*n+idx}']+[f's{i}' for i in range(len(squares))])+']')
            r.update(lower=str(bound),gap=str(ub-bound),dual_multiplier=str(factor))
            lb=bound
        if lb==ub:
            lemma='sharpened' if dual else 'result'
            L.extend([f'theorem minimal {decl} (h : fits {names}) : cost {vector(best)} ≤ cost {names} := by',
                      f'  rw [attained]; exact {lemma} {names} h'])
    L+=['#print axioms result','end','end GlobalCheck','']
    return '\n'.join(L),r

def square(d):
    # A rational radical isolator with optional negative branch.
    require(set(d)=={'schema','radicand','branches','nominal','digits'},'bad square schema')
    a,t=q(d['radicand']),q(d['nominal'])
    digits=d['digits']
    require(a>0 and type(digits) is int and 1<=digits<=12 and
            d['branches'] in ('positive','both'),'positive radicand and 1 to 12 digits required')
    n=10**digits
    m=isqrt(a.numerator*n*n//a.denominator)
    lo,hi=Q(m,n),Q(m+1,n)
    both=d['branches']=='both'
    pick='(-r)' if both and t<0 else 'r'
    L=['import LeanCAP.NormalForms','open Real','namespace GlobalCheck','noncomputable section',
       f'def r : ℝ := √{lit(a)}',f'def cost (x : ℝ) := (x-{lit(t)})^2',
       f'def fits (x : ℝ) : Prop := x^2={lit(a)}'+('' if both else ' ∧ 0 ≤ x'),
       f'theorem sqr : r^2={lit(a)} := Real.sq_sqrt (by norm_num)',
       'theorem pos : 0 < r := by unfold r; positivity',
       f'theorem isolate : {lit(lo)} ≤ r ∧ r < {lit(hi)} := by',
       '  constructor <;> nlinarith [sqr,pos]',
       f'theorem feasible : fits {pick} := by unfold fits; simp [sqr,pos.le]',
       'theorem complete (x : ℝ) (h : fits x) : x=r ∨ x= -r := by',
       '  exact eq_or_eq_neg_of_sq_eq_sq _ _ (Eq.trans '+('h' if both else 'h.1')+' sqr.symm)']
    if both:
        L+=['theorem multiple : fits r ∧ fits (-r) ∧ r ≠ -r := by',
            '  unfold fits; refine ⟨sqr,by rw [neg_sq,sqr],by linarith [pos]⟩']
    else:
        L+=['theorem unique (x : ℝ) (h : fits x) : x=r := by',
            '  rcases complete x h with e|e','  · exact e','  · linarith [h.2,pos]']
    L+=[f'theorem result (x : ℝ) (h : fits x) : cost {pick} ≤ cost x := by']
    if both:
        L+=['  rcases complete x h with e|e <;> rw [e] <;> unfold cost <;> nlinarith [pos]']
    else: L+=['  rw [unique x h]']
    L+=['#print axioms result','end','end GlobalCheck','']
    return '\n'.join(L),dict(outcome='feasible',identifiable=not both,
            positive_root_interval=[str(lo),str(hi)],nearest=('-' if pick!='r' else '')+f'sqrt({a})',
            tied=both and t==0,gap='0')


def certificate(d):
    if d.get('schema')=='leancap.square/1': return square(d)
    require(d.get('schema')=='leancap.nonlinear/1','bad nonlinear schema')
    return subdivision(d)
