import json
from pathlib import Path
from reconcile180 import replay, certificate

if __name__ == "__main__":
    for name, edit in [
        ("picard", ("y 0 = center", "y 0 ≠ center")),
        ("flip", ("0 < x ∧ x^2=", "x < 0 ∧ x^2=")),
        ("circle", ("1-2*(1/4:ℝ)", "2-2*(1/4:ℝ)")),
        ("stuart", ("= 2*π", "= 3*π")),
        ("search", None),
    ]:
        src, r = certificate(
            json.loads(Path("examples200", name + ".json").read_text())
        )
        print("BEGIN", name, r, flush=True)
        print(replay(src)[-350:], flush=True)
        if edit:
            assert edit[0] in src
            try:
                replay(src.replace(*edit))
            except ValueError as e:
                assert "error" in str(e)
                print("REJECTED", name, flush=True)
            else:
                raise AssertionError(name)
