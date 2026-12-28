# LeanCAP 1.0.0

*Dedicated to Mosche and Mitzie.*

Given a finite system F(x,p) = 0 and an approximate point, LeanCAP can isolate a simple fold or certify a connected union of solution arcs. Python proposes certificates. Lean checks the mathematics of each accepted certificate. See [the methods manuscript](manuscript/LeanCAP-Manuscript.pdf) and [the public contract](API.md).

## Install and reproduce

Start in a fresh extraction of the source tree on Linux x86-64. Use Bash, Git, GNU coreutils, Python 3.12 with venv and pip, and elan on PATH. Allow network access for the Lean toolchain, pinned Lake packages, Mathlib cache and Python wheels. Run commands from the project root.

    sha256sum -c SHA256SUMS
    bash install.sh
    .venv/bin/leancap --version
    bash rc/reproduce.sh

The installer builds 25 Lean modules sequentially, tests a coupled fold and leaves a project-local executable. Keep this directory in place. Reinstall after moving it. The reproduction script uses a temporary working directory, compares public signatures, regenerates two certificates and two Lean files for the rational fixture, checks failure modes and replays the exported proofs.

For a preinstalled Lean 4.28.0 and cached Mathlib v4.28.0, set LEAN_PATH to absolute colon-separated library directories for Mathlib and its eight dependencies. Exclude all previous LeanCAP builds. With both wheels in an absolute directory WHEELS, replace the install command with

    PIP_NO_INDEX=1 PIP_FIND_LINKS="$WHEELS" bash install.sh --cached

The cached route avoids direct GitHub dependency downloads. See RELEASE.md for test results and limitations.

## Try a continuation

    source .venv/bin/activate
    leancap trace examples10/coupled.json --charts 5 --step 0.02 -o result.json
    leancap check-path result.json --model examples10/coupled.json
    leancap export-path result.json --model examples10/coupled.json -o MyPath.lean
    LEAN_PATH="$PWD:$(cat .venv/lean-path)" lean -o MyPath.olean MyPath.lean

Use fresh output paths. Compare the generated original equations to the intended model. For a single fold use discover followed by verify. See MODEL.md for the grammar, CONTINUATION.md for the numerical algorithm, and V11.md for prior examples.

## Full historical suite

With the environment activated, run **lake env bash verify.sh** after normal installation. For the cached route use **LEAN_PATH="$(cat .venv/lean-path)" bash verify.sh**. This rebuilds 90 modules and runs the audits and regressions, including the dedicated large-system benchmarks. Allow substantially more time and memory than the default engine installation. CI runs this suite on tags and manual dispatch.
