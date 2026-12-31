from studio.research import load_example
from reconcile180 import certificate, replay

src, r = certificate(load_example("diffusion"))
print(r, flush=True)
print(replay(src)[-350:], flush=True)
true = "theorem sample2 : Growing"
assert true in src
try:
    replay(src.replace(true, "theorem sample2 : Quiet"))
except ValueError as exc:
    assert "error" in str(exc)
else:
    raise AssertionError("accepted a reversed growth claim")
print("PASS diffusion proof and rejected false quiet mode")

from studio.research import package, review

blob, r = package(load_example("automatic"), True)
assert r["status"] == "Lean replay" and r["claim"] == "Stable"
assert review(blob)["report"] == r
print("PASS auto selection, end-to-end proof and regenerated package")
