"""Deterministic search checks, no Lean invocation."""
from piecewise import solve,X,sp
from random import Random
rng=Random(130)
def arr(f):
 return [str(x) for x in reversed(sp.Poly(f,X).all_coeffs())]
for i in range(72):
 cuts=[-3,-1,0,3]
 level=rng.randint(-2,2)
 pieces=[]
 expected=[]
 for j,(a,b) in enumerate(zip(cuts,cuts[1:])):
  r=[rng.randint(-4,4) for _ in range(rng.randint(1,4))]
  p=rng.choice(r+[rng.randint(-3,3)])
  d=X-p
  f=sp.prod(X-u for u in r)
  pieces.append(dict(num=arr(f+level*d),den=arr(d)))
  expected.extend(u for u in set(r) if u!=p and a<=u and (u<b or (j==2 and u==b)))
 source,res=solve(dict(schema='leancap.pieces/1',pieces=pieces,level=str(level),cuts=list(map(str,cuts))))
 assert len(expected)==res['count'],(i,res,expected)
print('PASS 72 seeded piecewise tests, 216 pieces, known factorizations')
