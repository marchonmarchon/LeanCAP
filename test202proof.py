from pathlib import Path
import json
from reconcile180 import certificate, replay

failures = []
for k, old, new in [
    ("energy", ": Antitone (fun", ": Monotone (fun"),
    ("track", "Reach F (1/16:ℝ)", "Reach F (1/8:ℝ)"),
    ("logistic", "|d2 x| < 1", "|d2 x| > 1"),
    ("forced", "Function.Periodic y 1", "¬ Function.Periodic y 1"),
]:
    d = json.loads(Path("examples202", k + ".json").read_text())
    src, r = certificate(d)
    print("BEGIN", k, r, flush=True)
    try:
        print(replay(src)[-350:], flush=True)
    except ValueError as e:
        print(str(e)[:10000], flush=True)
        failures.append(k)
        continue
    assert old in src
    try:
        replay(src.replace(old, new, 1))
    except ValueError as e:
        assert "error" in str(e)
        print("REJECTED", k, flush=True)
    else:
        raise AssertionError(k)

assert not failures, failures
