"""Replay genuine claims and require Lean to reject modified conclusions."""

import json
from pathlib import Path
from reconcile180 import certificate, replay

cases = [
    ("floquet", "(t+T)=exp ((-2:ℝ)*T)", "(t+T)=exp ((2:ℝ)*T)"),
    ("ricker", "f (1/2:ℝ)=(3/2:ℝ) ∧", "f (1/2:ℝ)=(1/2:ℝ) ∧"),
    ("cusp", "x=(-3:ℝ) ∨", "x=(-4:ℝ) ∨"),
    ("bautin", "> 1 := by", "< 1 := by"),
]
fail = []
for name, old, new in cases:
    d = json.loads(Path("examples203", name + ".json").read_text())
    src, r = certificate(d)
    print("BEGIN", name, r, flush=True)
    try:
        print(replay(src)[-320:], flush=True)
    except ValueError as exc:
        print(str(exc)[:16000], flush=True)
        fail.append(name)
        continue
    assert old in src
    try:
        replay(src.replace(old, new, 1))
    except ValueError as exc:
        assert "error" in str(exc)
        print("REJECTED", name, flush=True)
    else:
        fail.append(name + " mutation accepted")
assert not fail, fail
