"""Independent benchmark sanity check. No importer or Lean code used."""
from fractions import Fraction as Q
def f(x):
    return x**5+x
r=Q(1,16)
for width in (Q(1,64),Q(3,128)):
    assert f(1-width)+f(1+r)>4
    for i in range(1,257):
        fixed=1-width*i/256
        low,high=Q(1),1+r
        def F(z):
            return f(z)+f(fixed)-4
        assert F(low)<0<F(high)
        for _ in range(64):
            mid=(low+high)/2
            if F(mid)>0:
                high=mid
            else:
                low=mid
        assert F(low)<=0<=F(high) and high-low==Q(1,2**68)
    print(f'PASS: 256 exact brackets at width {width}, endpoint in [{float(low):.14f}, {float(high):.14f}] (rounded)')
assert f(1)+f(1)==4
print("PASS: seam and 512 rational bisection checks.")
