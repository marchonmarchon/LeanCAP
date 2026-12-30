"""Regression and rejection tests for the two-polynomial certificate generator."""
import json, random, sys
from pathlib import Path
import sympy as sp
from classify import proposal,verify

examples=Path(__file__).resolve().parent/"examples140"
expected={"coexistence":1,"competition":4,"empty":0,"repeated":1,
          "intersection":2,"quadrant":1,"boundary":1}
for name,n in expected.items():
    f=examples/(name+".json")
    source,res=proposal(f.read_text())
    assert res["count"]==len(res["search_intervals"])==n
    assert source==f.with_suffix(".lean").read_text()
    if name=="competition":
        assert res["projection_y_coefficient"] not in [0,1,-1]
    if "--lean" in sys.argv:
        verify(source)
    print(name,n,"replayed" if "--lean" in sys.argv else "proposal checked",flush=True)

def rejected(d):
    try:
        proposal(json.dumps(d))
    except ValueError:
        return
    raise AssertionError("invalid input accepted")
model=json.loads((examples/"intersection.json").read_text())
for v in [[1,"0","1","2"],["0","1","3","2"],None,["0","1"]]:
    rejected(model|dict(box=v))
for t in [["x",0,1],["1",True,0],["1",-1,0],["1",3,2],["0",0,0],["1/0",0,0]]:
    rejected(model|dict(equations=[[t],model["equations"][1]]))
rejected(model|dict(level="0"))
rejected(model|dict(equations=[model["equations"][0]]*2))
# Neither coordinate separates the four points of this grid without a shear.
grid=dict(schema="leancap.planar/1",equations=[[["1",2,0],["-1",0,0]],[["1",0,2],["-1",0,0]]])
assert proposal(json.dumps(grid))[1]["count"]==4
# Incompatible equations generate the unit ideal.
incompatible=dict(schema="leancap.planar/1",equations=[[["1",1,0]],[["1",1,0],["1",0,0]]])
assert proposal(json.dumps(incompatible))[1]["count"]==0

# Independently count a finite grid in two original coordinates after invertible
# equation mixing. Compare a random closed box with explicit enumeration.
rng=random.Random(140)
x,y=sp.symbols("x y")
def row(f):
    return [[str(v),i,j] for (i,j),v in sp.Poly(f,x,y).terms()]
for i in range(24):
    xs,ys=[rng.sample(range(-3,4),2) for _ in range(2)]
    a,b=sorted(rng.sample(range(-4,5),2))
    c,d=sorted(rng.sample(range(-4,5),2))
    f=sp.prod(x-t for t in xs)
    g=sp.prod(y-t for t in ys)
    data=grid|dict(equations=[row(f+g),row(f-g)],box=list(map(str,[a,b,c,d])))
    _,r=proposal(json.dumps(data))
    assert r["count"]==sum(a<=u<=b and c<=v<=d for u in xs for v in ys)
print("PASS 24 independently enumerated boxes and rejection controls",flush=True)

if "--lean" in sys.argv:
    verify(proposal(json.dumps(incompatible))[0])
    verify(proposal(json.dumps(grid))[0])
    def refuse(src,bad):
        assert bad!=src
        try:verify(bad)
        except ValueError as err:
            assert "error" in str(err)
            return
        raise AssertionError("invalid certificate accepted")
    src=(examples/"intersection.lean").read_text()
    refuse(src,src.replace("model z.1 z.2}.encard = 2","model z.1 z.2}.encard = 1"))
    refuse(src,src.replace("def model (x y : ℝ) : Prop := ","def model (x y : ℝ) : Prop := 1 + "))
    src=(examples/"quadrant.lean").read_text()
    refuse(src,src.replace("(0) ≤ z.1","(2) ≤ z.1"))
    print("PASS false count, changed original equation and changed region rejected")
