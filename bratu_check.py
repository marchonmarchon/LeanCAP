"""Independent high-precision checks. No LeanCAP imports or symmetry reduction."""
import mpmath as mp
mp.mp.dps=85

def residual(x,y,p):
    return 18*x-9*y-p*mp.exp(x),18*y-9*x-p*mp.exp(y)

def extended(x,y,p):
    return (*residual(x,y,p),(18-p*mp.exp(x))*(18-p*mp.exp(y))-81)

def require(ok):
    if not ok: raise ArithmeticError('independent check failed')

x,y,p=mp.findroot(extended,(mp.mpf('.91'),mp.mpf('1.11'),mp.mpf('3.2')))
eps=mp.mpf('1e-65')
require(max(map(abs,extended(x,y,p)))<eps)
require(max(abs(x-1),abs(y-1),abs(p-9/mp.e))<eps)
require(mp.mpf('3.310914970') < p < mp.mpf('3.310914971'))
print("PASS: independent three-equation fold solve",mp.nstr(p,32))
for divisor in (64,128,256,1024,4096):
    t=p-mp.mpf(1)/divisor
    roots=[]
    for seed in (('.64','.73'),('1.32','1.24')):
        a,b=mp.findroot(lambda u,v: residual(u,v,t),tuple(map(mp.mpf,seed)),maxsteps=60)
        require(max(map(abs,residual(a,b,t)))<eps)
        require(abs(a-b)<eps and mp.mpf('.5')<a<mp.mpf('1.5'))
        roots.append(a)
    require(roots[0]<1<roots[1])
    print('PASS: two coupled roots for peak - 1/'+str(divisor),*(mp.nstr(a,15) for a in roots))
# Numerical differentiation is separate from the symbolic Lean proof.
for u in (mp.mpf('.5'),mp.mpf('1'),mp.mpf('1.5')):
    for t in (3,p,4):
        f=lambda x: residual(x,mp.mpf('1'),t)[0]
        j=mp.diff(f,u); h=mp.diff(f,u,2)
        require(-6<=j<=15 and -24<=h<=-3)
        require(abs(j-18+t*mp.exp(u))<eps and abs(h+t*mp.exp(u))<eps)
print('PASS: nine numerical Jacobian and Hessian spot checks.')
