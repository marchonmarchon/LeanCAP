"""Benchmark checks using standard-library rational arithmetic, independent of sparse.py."""
from fractions import Fraction as Q
from itertools import product

def fold():
    # A direct scalar bisection after substituting each section.
    for d,h in ((0,-Q(1,64)),(Q(1,2),Q(3,128))):
        previous=Q(0)
        for i in range(1,257):
            s=h*i/256
            def value(y):
                x=s-d*y
                return y-x*x-x*y-y*y
            lo,hi=Q(0),Q(1,8)
            assert value(lo)<0<value(hi)
            for _ in range(64):
                mid=(lo+hi)/2
                if value(mid)>0: hi=mid
                else: lo=mid
            assert value(lo)<=0<=value(hi) and hi-lo==Q(1,2**67)
            assert previous<lo
            assert max(abs(s-d*lo),abs(s-d*hi))<Q(1,8)
            assert (s-d*lo)*h>0 and (s-d*hi)*h>0
            previous=hi
        print(f"PASS: 256 rational brackets with d={d}, last y approx {float(lo):.14f}")
    # For the tilted section Q(s-y/2,y)=s²+3y²/4.
    for s,y in product((Q(-1,64),Q(3,128)),(Q(-1,8),Q(1,8))):
        x=s-y/2
        assert x*x+x*y+y*y==s*s+3*y*y/4
    assert 6*Q(1,8)==Q(3,4) and Q(3,128)<Q(1,32)
    print("PASS: independent chart endpoint and contraction arithmetic.")

def mixed():
    # Direct iteration with rounding to a dyadic grid. Check the exact residual.
    x,y,z=Q(1),Q(0),Q(0)
    def F(x,y,z):
        return 2*x+y+x*y*z-Q(129,64), x-y+z*z-1, z+y**3-Q(1,64)
    def round_grid(t):
        return Q(round(t*2**96),2**96)
    for _ in range(24):
        a,b,c=F(x,y,z)
        x,y,z=map(round_grid,(x-(a+b)/3,y-(a-2*b)/3,z-c))
    assert max(abs(x-1),abs(y),abs(z))<Q(1,16)
    assert max(map(abs,F(x,y,z)))<Q(1,2**90)
    print("PASS: mixed system exact residual below 2^-90 at rounded iterate",tuple(map(float,(x,y,z))))
if __name__=='__main__':
    if not __debug__: raise RuntimeError("run without -O")
    fold()
    mixed()
