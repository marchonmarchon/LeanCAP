"""Generate exact certificates or translate external certificates to Lean."""
import argparse
import json
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

def rat(x):
    if type(x) not in (str, int):
        raise ValueError("use integer or rational string")
    return Q(x)

def read_base(d):
    n = d["degree"]
    if type(n) is not int or not 1 <= n <= 128:
        raise ValueError("degree outside 1..128")
    return n, rat(d["coefficient"]), rat(d["radius"])

def search(d):
    n,c,r = read_base(d)
    if c <= 0 or not 0 < r <= 1:
        raise ValueError("need c > 0 and 0 < r <= 1")
    m = 1/(n+c)
    worst = max(abs(1-m*(n*x**(n-1)+c)) for x in (1-r,1+r))
    q = Q(ceil(32*worst),16)
    if q >= 1:
        raise ValueError("no contraction at this radius")
    charts = []
    for H in d["trials"]:
        t = rat(H)
        if t <= 0:
            raise ValueError("positive trial step required")
        k = 0
        while t >= (1-q)*r:
            t /= 2
            k += 1
        charts.append(dict(inverse=str(m), q=str(q), trial=H, halves=k))
    if len(charts) != 2:
        raise ValueError("two charts required")
    return dict(degree=n, coefficient=str(c), radius=str(r), charts=charts)

def lit(x):
    return f"({x.numerator}/{x.denominator})"

def emit(d):
    n,c,r = read_base(d)
    f = f"(poly {n-1} {lit(c)})"
    R = lit(r)
    rows = ["import LeanCAP.Polynomial", "namespace LeanCAP.Imported",
            "open LeanCAP.Implicit", ""]
    widths = []
    if len(d["charts"]) != 2:
        raise ValueError("two charts required")
    for name,ch in zip(("left","right"),d["charts"]):
        m,q,t = [rat(ch[i]) for i in ("inverse","q","trial")]
        k = ch["halves"]
        if type(k) is not int or not 0 <= k <= 256:
            raise ValueError("invalid halving count")
        h = f"({lit(t)}*(1/2:ℝ)^{k})"
        widths.append(h)
        rows += [f"theorem {name} : Check {f} {lit(m)} {R} {h} {lit(q)} := by",
                 "  apply polyCheck <;> norm_num [slopeAt]", ""]
        if k:
            rows += [f"theorem {name}Previous : (1-{lit(q)})*{R} ≤ {lit(t)}*(1/2:ℝ)^{k-1} := by",
                     "  norm_num", ""]
    rows += [f"theorem validated : Trace {f} {R} {widths[0]} {widths[1]} :=",
             "  polyRun (by norm_num) (by norm_num) left right",
             "end LeanCAP.Imported", ""]
    return "\n".join(rows)

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("mode",choices=["search","import"])
    p.add_argument("file",type=Path)
    a = p.parse_args()
    d = json.loads(a.file.read_text())
    print(json.dumps(search(d), indent=2) if a.mode=="search" else emit(d),end="\n" if a.mode=="search" else "")
