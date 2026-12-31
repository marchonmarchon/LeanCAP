"""Run only our locally generated fixture in each numerical environment."""

import json, subprocess, tempfile, sys
from pathlib import Path
from studio.exchange import extract, exports
from studio.research import load_example


def main():
    # Non-default parameter and state arguments catch accidental hardcoding.
    codes = exports(extract(load_example("source")))
    tests = [
        [
            sys.executable,
            "-c",
            "from rhs import *; print(*rhs(0,initial), *rhs(1,[2,3],[2,4]))",
        ],
        [
            "julia",
            "--startup-file=no",
            "-e",
            'include("rhs.jl"); println(join(vcat(rhs(initial,parameters,0),rhs([2.,3.],[2.,4.],1))," "))',
        ],
        [
            "octave",
            "--quiet",
            "--no-init-file",
            "--eval",
            "printf('%.15g ',[rhs();rhs(1,[2;3],[2;4])]);",
        ],
        [
            "Rscript",
            "--vanilla",
            "-e",
            'source("rhs.R"); cat(rhs(0,initial)[[1]],rhs(1,c(2,3),c(2,4))[[1]])',
        ],
    ]
    with tempfile.TemporaryDirectory() as path:
        for k, content in codes.items():
            Path(path, k).write_bytes(content)
        for cmd in tests:
            raw = subprocess.check_output(cmd, text=True, cwd=path, timeout=120)
            assert list(map(float, raw.split())) == [0, 0.5, 4, -4], raw
            print("PASS native RHS", cmd[0])


if __name__ == "__main__":
    main()
