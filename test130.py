"""Run python test130.py for search checks. Add --lean in the installed environment."""
from fractions import Fraction as Q
from pathlib import Path
import json,sys,subprocess,tempfile,os
import sympy as sp
from classify import proposal,verify
root=Path(__file__).resolve().parent
examples=root/"examples130"
def check(d):
    return proposal(json.dumps(d))[1]
def reject(text):
    try: proposal(text)
    except ValueError: return
    raise AssertionError(text)

for file in examples.glob("*.json"):
    source,result=proposal(file.read_text())
    if file.with_suffix(".lean").exists():
        assert source==file.with_suffix(".lean").read_text()
    if "count" in result:
        assert result["count"]=={"pieces":3,"endpoints":3,"removable":0}[file.stem]
    else:
        a,b=Q(result["A"]),Q(result["b"])
        l,h=map(Q,result["peak_q"])
        assert (b+2*l)*(1+l)**2<a*(1-b)<(b+2*h)*(1+h)**2
        low,high=map(Q,result["upper"])
        assert high-low<Q(1,10**14)
        if file.stem=="exact":
            assert low<Q(25,12)<high and l<Q(1,2)<h
        else:
            assert Q("1.2201153171")<low<high<Q("1.2201153173")
    if "--lean" in sys.argv:
        verify(source)
    print(file.name,"replayed" if "--lean" in sys.argv else "proposal checked",flush=True)

# Independent fixed-level check by clearing the two signed denominators.
x=sp.Symbol("x")
def roots(A,b,p):
    out=0
    for sign in [1,-1]:
        f=(A-x*(1+sign*x))*(b+sign*x)-p*(1+sign*x)
        # Count each distinct real root once, with zero owned by the right piece.
        out+=sum(1 for z in sp.Poly(f,x).real_roots(multiple=False)
                 if (z[0]>=0 if sign==1 else z[0]<0))
    return out
R=sp.Rational
assert [roots(3,R(3,10),p) for p in [0,R(9,10),1,R("1.2201153171"),R("1.2201153173"),2]]==[1,2,3,3,1,1]
assert [roots(R(9,2),R(1,3),p) for p in [0,R(3,2),2,R(25,12),3]]==[1,2,3,2,1]
print("PASS independent signed cubics at eleven levels including exact upper equality")

model=json.loads((examples/"stommel.json").read_text())
for patch in [dict(A=3),dict(A="0"),dict(b="0"),dict(b="1"),dict(b="3/4"),dict(A="3.0"),dict(extra="1"),dict(A="1/0")]:
    reject(json.dumps(model|patch))
reject('{"A":"3",'+json.dumps(model)[1:])
d=json.loads((examples/"pieces.json").read_text())
for patch in [dict(cuts=["0","0","1"]),dict(pieces=[]),dict(level=0),dict(pieces=[dict(num=["0"],den=["1"])]*2),dict(pieces=[dict(num=["1"],den=["0"])]*2)]:
    reject(json.dumps(d|patch))
with tempfile.TemporaryDirectory() as tmp:
    args=[sys.executable,str(root/"leancap"),"classify",str(examples/"stommel.json")]
    p=subprocess.run(args,env=dict(os.environ,PATH=""),cwd=tmp,capture_output=True)
    assert p.returncode and not p.stdout
    out=Path(tmp)/"cert.lean"
    p=subprocess.run(args+["--preview","--emit",str(out)],cwd=tmp,capture_output=True)
    assert json.loads(p.stdout)["status"]=="unverified"
    assert subprocess.run(args+["--preview","--emit",str(out)],cwd=tmp,capture_output=True).returncode
if "--lean" in sys.argv:
    src=proposal((examples/"pieces.json").read_text())[0]
    bad=src.replace("holds x}.encard = 3","holds x}.encard = 4")
    assert bad!=src
    try:verify(bad)
    except ValueError as e: assert "error" in str(e)
    else:raise AssertionError("false count accepted")
print("PASS rejection controls")
