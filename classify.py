"""Exact proposals and Lean verification for global and compact counts."""
import argparse, json, os, re, subprocess, tempfile
from pathlib import Path
from fractions import Fraction as Q

ROOT = Path(__file__).resolve().parent

def strict(items):
    if len(dict(items)) != len(items):
        raise ValueError("duplicate field")
    return dict(items)

def rational(s):
    if type(s) is not str or not re.fullmatch(r"[0-9]{1,12}(/[1-9][0-9]{0,11})?", s):
        raise ValueError("expected an exact unsigned integer or fraction string")
    return Q(s)

def proposal(data):
    d = json.loads(data, object_pairs_hook=strict)
    if type(d) is dict and d.get("schema") == "leancap.planar/1":
        from planar import generate
        return generate(d)
    if type(d) is dict and d.get("schema") == "leancap.pieces/1":
        from piecewise import solve
        return solve(d)
    if type(d) is not dict or set(d) != {"schema","A","b"} or d["schema"] != "leancap.stommel/1":
        raise ValueError("expected leancap.stommel/1 with A and b only")
    A, b = rational(d["A"]), rational(d["b"])
    K = A*(1-b)
    if not K > b > 0:
        raise ValueError("requires A*(1-b) > b > 0")
    def g(q):
        return (b+2*q)*(1+q)**2-K
    l, h = Q(0), A+1
    for _ in range(192):
        t = (l+h)/2
        if g(t) == 0:
            l, h = (l+t)/2, (h+t)/2
        elif g(t) < 0:
            l = t
        else:
            h = t
        low, high = (A/(1+h)-h)*(b+l), (A/(1+l)-l)*(b+h)
        if low > A*b and max(h-l,high-low) < Q(1,10**14):
            break
    else:
        raise ValueError("no sufficiently narrow bracket")
    if not g(l) < 0 < g(h):
        raise ValueError("invalid bracket")
    src = f"""import LeanCAP.Classification
open LeanCAP.Classification Set
namespace GlobalCheck
theorem result :
    ∃ q ∈ Ioo ({l} : ℝ) ({h}), peakEq ({b}) q = ({A})*(1-({b})) ∧
      (∀ r ≥ 0, peakEq ({b}) r = ({A})*(1-({b})) → r = q) ∧
      flow ({A}) ({b}) q ∈ Icc ({low}) ({high}) ∧
      regimes (states ({A}) ({b})) ({A*b}) (flow ({A}) ({b}) q) := by
  have h := certified (A := {A}) (b := {b}) (lo := {l}) (hi := {h})
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [peakEq]) (by norm_num [peakEq]) (by norm_num)
  norm_num [height] at h ⊢
  exact h
#print axioms result
end GlobalCheck
"""
    return src, dict(A=str(A), b=str(b), lower=str(A*b), peak_q=[str(l),str(h)],
                     upper=[str(low),str(high)], counts=[1,2,3,2,1])

def verify(src, *, spectral=False, extension=False):
    env = os.environ.copy()
    with tempfile.TemporaryDirectory() as tmp:
        paths = [os.path.abspath(p) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([tmp,str(ROOT),*paths])
        env["ELAN_TOOLCHAIN"] = (ROOT/"lean-toolchain").read_text().strip()
        path = Path(tmp)
        (path/"GlobalCheck.lean").write_text(src)
        for args in (["-o","GlobalCheck.olean","GlobalCheck.lean"],
                     ["--run",str(ROOT/"ReplayGlobal.lean")],
                     [str(ROOT/("Audit160.lean" if extension else "AuditSpectrum.lean" if spectral else "AuditGlobal.lean"))]):
            p = subprocess.run(["lean","-j1",*args],cwd=path,env=env,text=True,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if p.returncode:
                raise ValueError(p.stdout or "Lean failed")
            if args[0] == "-o":
                m = re.search(r"'GlobalCheck.result' depends on axioms: \[([^]]*)\]",p.stdout)
                if not m or set(map(str.strip,m[1].split(","))) != {"propext","Classical.choice","Quot.sound"}:
                    raise ValueError("axiom audit failed " + p.stdout)
            elif args[0] == "--run" and not re.search(r"PASS: 1 modules, [1-9][0-9]* theorem entries replayed",p.stdout):
                raise ValueError("empty replay")
            elif len(args)==1 and ("PASS spectral dependencies and axiom audit" if spectral else "PASS generated classification dependencies and axiom audit") not in p.stdout:
                raise ValueError("missing dependency audit")

def main():
    ap = argparse.ArgumentParser(prog="leancap classify")
    ap.add_argument("input",type=Path)
    ap.add_argument("--emit",type=Path,help="also write the generated theorem to a new file")
    ap.add_argument("--preview",action="store_true",help="skip Lean, unverified proposal only")
    args = ap.parse_args()
    try:
        src, result = proposal(args.input.read_text())
        if not args.preview:
            verify(src)
        if args.emit:
            with args.emit.open("x") as f:
                f.write(src)
        result["status"] = "unverified" if args.preview else "lean-replayed"
        print(json.dumps(result,sort_keys=True))
    except (ValueError,OSError) as e:
        ap.error(str(e))
