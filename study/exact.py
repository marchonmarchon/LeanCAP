"""Python 3.10+, standard library. All comparisons exact. Run alongside the proof note."""
from fractions import Fraction as Q
from pathlib import Path
from decimal import Decimal, getcontext
from itertools import product
import json
if not __debug__: raise RuntimeError("enable assertions")
getcontext().prec=42
def dec(q):return Decimal(q.numerator)/Decimal(q.denominator)
def vec(s):return list(map(Q,s.split()))
def bracket(f,l,h):
    l,h=Q(l),Q(h)
    assert f(l)<0<f(h)
    for _ in range(156):
        m=(l+h)/2
        if f(m)<0:l=m
        elif f(m)>0:h=m
        else:return m,m
    return l,h
def check(name,X,T,F):
    model=json.loads(Path(name+'.json').read_text())
    cert=json.loads(Path(name+'.json.cert').read_text())
    assert model==cert['model'] and model['states']==['x'] and model['parameter']=='t'
    assert len(model['equations'])==1 and cert['pivot']==0
    def ev(z,x,t):
        if z=='x':return x
        if z=='t':return t
        if type(z)!=list:return Q(z)
        op,a,b=z
        assert op in ['+','*']
        a,b=ev(a,x,t),ev(b,x,t)
        return a+b if op=='+' else a*b
    # Tensor-grid identity check with structural degree bound.
    def deg(z,v):
        if type(z)!=list:return int(z==v)
        op,a,b=z
        return (max if op=='+' else lambda i,j:i+j)(deg(a,v),deg(b,v))
    z=model['equations'][0]
    assert deg(z,'x')<=9 and deg(z,'t')<=1
    for x,t in product(range(10),range(2)):assert ev(z,Q(x),Q(t))==F(Q(x),Q(t))
    D=2**256
    assert cert['radius']==2**176 and len(cert['center'])==3
    for c,(l,h) in zip(cert['center'],[X,(1,1),T]):
        assert c-cert['radius']<l*D<=h*D<c+cert['radius']
    print(name, 'x',*[dec(v) for v in X],'t',*[dec(v) for v in T])
a,b,c,d,e,f=vec('1.4710 .000067954 -3.2617 -.00044833 2.4913 .00074680')
E=vec('.00005 .0000000005 .00005 .000000005 .00005 .000000005')
def disc(t,k=0):
    A,B,C,D,H,I=[v+k*w for v,w in zip((a,b,c,d,e,f),E)]
    return (C+D*t-1)**2-4*(A+B*t)*(H+I*t)
assert a>E[0] and b>E[1] and c+E[2]<1 and d+E[3]<0 and e>E[4] and f>E[5]
assert abs(d)+E[3]>0 and (abs(d)+E[3])**2<4*(b-E[1])*(f-E[5])
assert disc(0,1)>0 and disc(2600,1)>0
for k in [-1,0,1]:
    T=bracket(lambda t:-disc(t,k),2788,2792)
    print('coefficient shift',k,'root',dec(T[0]),'D(2600)',dec(disc(2600,k)))
    if k==0:
        l,h=T
        X=((1-c-d*l)/(2*(a+b*h)),(1-c-d*h)/(2*(a+b*l)))
        check('fit0',X,T,lambda x,t:(a+b*t)*x**2+(c+d*t-1)*x+e+f*t)
        fit=T
# Max required loading on low branch. z=x/K, L=s*K*z-R*z^8/(1+z^8).
def lake(s,K,R,j,nominal=False):
    def g(z):return 8*R*z**7-s*K*(1+z**8)**2
    assert g(Q(1))>0 and g(0)<0 and g(2)<0
    assert (Q(4,5)**8)<Q(7,9) and g(Q(4,5))>0
    l,h=bracket(g,0,Q(4,5))
    def ramp(z,w):return 6*((s*K*z-R*w**8/(1+w**8))/j-600)
    T=(ramp(l,h),ramp(h,l))
    # Second turn is a minimum, below the loading at z=1.
    assert ramp(Q(1),Q(1))<0 and T[0]>0
    if nominal:
        check('lake0',(K*l,K*h),T,lambda x,t:(j*(600+t/6)-s*x)*(K**8+x**8)+R*x**8)
        assert T[1]<fit[0]
        print('gap',dec(fit[0]-T[1]),dec(fit[1]-T[0]))
    return T
lake(*vec('.85 2.4 3.8 .00115'),True)
for u in [-1,1]:
    s=Q('.85')+u*Q('.005');K=Q('2.4')+u*Q('.05')
    R=200*(Q('.019')-u*Q('.0005'));j=Q('.00115')-u*Q('.000005')
    T=lake(s,K,R,j)
    print('lake extreme',u,dec(T[0]),dec(T[1]))
print('PASS')
