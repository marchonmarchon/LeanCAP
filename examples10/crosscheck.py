"""Independent scalar reduction of the two explicit equations in coupled.json.
No imports from the search, generic interval checker, Lean generator or CAS.
"""
from fractions import Fraction as F
from pathlib import Path
import json

folder = Path(__file__).resolve().parent
c = json.loads((folder/'coupled.fold.json').read_text())
assert c['model']==json.loads((folder/'coupled.json').read_text())
assert c['model']['equations']==[
    ['+','x',['*','1/2',['+',['*','y','y'],1]]],
    ['+',['+',['exp','x'],['*','y',['+',1,'x']]],'p']]
assert c['model']['states']==['x','y'] and c['model']['parameter']=='p' and c['pivot']==1
centers = [F(a,2**256) for a in c['center']]
r = F(c['radius'],2**256)
assert r == F(1,2**80)


def exp_bounds(x):
    assert -1<x<0
    t=s=F(1)
    for i in range(1,41):
        t *= x/i
        s += t
    return s+t*x/41,s  # decreasing alternating terms


def x(y):
    return -(1+y*y)/2


def slope(y, bound):
    return y*exp_bounds(x(y))[bound] - (1+x(y)) + y*y


a,b = [centers[1]+F(i,2**104) for i in (-1,1)]
assert 0<a<b<1 and slope(a,1)<0<slope(b,0)
# p''(y) = (1-y^2)*exp(x(y)) + 3y is strictly positive on (0,1).
lo,hi = x(b),x(a)
pmin = -exp_bounds(hi)[1]-b*(1+hi)
pmax = -exp_bounds(lo)[0]-a*(1+lo)
for z,(l,h) in zip(centers,[(lo,hi),(a,b),(-b,-a),(1,1),(pmin,pmax)], strict=True):
    assert z-r<l<=h<z+r
print('PASS independent rational bracket, slope signs, state, normalized tangent and parameter')
