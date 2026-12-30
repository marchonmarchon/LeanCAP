"""Paired exact partition benchmark. Timings exclude certificate compilation."""
from polynomial1100 import partition,s,asdict,enclosure,value,Q,require
from random import Random
from statistics import median
from time import perf_counter_ns

def reference(p,t):
    # Enclose the tails by shifting beyond all roots of the derivatives.
    f=asdict(p,t)
    df=asdict(s.diff(p,t),t)
    B=Q(1)
    for _ in range(45):
        tails=[s.Poly(p.subs(t,sign*(t+s.Rational(B))),t) for sign in (-1,1)]
        if all(all(v*r.TC()>0 for v in r.coeffs()) for r in tails): break
        B*=2
    else: raise ValueError('tail budget')
    cells=[]
    def split(a,b,k):
        require(k<24 and len(cells)<96,'root isolation inconclusive')
        u,v=enclosure(f,[(a,b)])
        l,h=enclosure(df,[(a,b)])
        if u>0 or v<0: cells.append((a,b,0,1 if u>0 else -1))
        elif (l>0 or h<0) and value(f,[a])*value(f,[b])<0:
            cells.append((a,b,1,1 if l>0 else -1))
        else:
            for j in range(2,14):
                c=a+(b-a)/j
                if value(f,[c]): break
            split(a,c,k+1)
            split(c,b,k+1)
    split(-B,B,0)
    return cells,tails,B



def compare():
    rng=Random(1100)
    t=s.Symbol('t')
    old,new=[],[]
    seen=set()
    for i in range(1000):
        while True:
            coeff=(1,)+tuple(rng.randint(-15,15) for _ in range(2+i%5))
            if coeff not in seen:break
        seen.add(coeff)
        p=s.Poly.from_list(coeff,gens=t,domain='QQ').sqf_part()
        f=p.as_expr()
        answer={}
        for fn,bag in ([(reference,old),(partition,new)][::1-2*(i%2)]):
            start=perf_counter_ns()
            answer[fn]=fn(f,t)
            bag.append((perf_counter_ns()-start)/1000)
        a,b=answer[reference],answer[partition]
        assert a[0]==b[0] and a[2]==b[2] and [r.as_expr() for r in a[1]]==[r.as_expr() for r in b[1]],(coeff,a,b)
        assert sum(row[2] for row in b[0])==p.count_roots(-s.oo,s.oo)
    print('PAIRED 1000 median us old new ratio',median(old),median(new),median(old)/median(new))
    for f in [-(t-1)*(t+3)/7,t**2-s.Rational(1,1000000),t*(t-1)*(t+1),t**8+1]:
        assert reference(f,t)[0]==partition(f,t)[0]
    print('PASS independent signs, roots and partition controls')


if __name__=='__main__':compare()
