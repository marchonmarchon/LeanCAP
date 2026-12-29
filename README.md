# LeanCAP 1.3.0

*Dedicated to Mosche and Mitzie.*

Given a finite system F(x,p) = 0 and an approximate point, LeanCAP can isolate a simple fold or certify a connected union of solution arcs. Python proposes certificates. Lean checks the mathematics of each accepted certificate. See [the v1.0 methods manuscript](manuscript/LeanCAP.pdf) and [the public contract](API.md).

## Install and reproduce

Use Linux x86-64 or Ubuntu under WSL. Start in the Linux home directory. You need Bash, Git, GNU coreutils, Python 3.12 with venv and pip, and [elan](https://github.com/leanprover/elan#installation). The installer downloads dependencies and the Mathlib cache.

    unzip LeanCAP-v1.3.0.zip
    cd LeanCAP

If you already have the source, start in its root instead. If your default Python differs, install Python 3.12 alongside it using [uv](https://docs.astral.sh/uv/getting-started/installation/) and run `uv python install 3.12`. The installer checks python3, python3.12 and then uv. Leave the system Python unchanged.

If Lean is missing, install elan from the link above and open a new terminal. From the project root run

    elan toolchain install "$(cat lean-toolchain)"
    lean --version

Expect Lean 4.28.0. Then run

    sha256sum -c SHA256SUMS &&
    bash install.sh &&
    source .venv/bin/activate &&
    leancap --version

Expect LeanCAP 1.3.0. In a new shell, run `source .venv/bin/activate` from the project root. To check reproducibility run

    bash rc/reproduce.sh

The installer builds 27 Lean modules sequentially, tests a coupled fold and leaves a project-local executable. Keep this directory in place. Reinstall after moving it. The reproduction script uses a temporary working directory, compares public signatures, regenerates two certificates and two Lean files for the rational fixture, checks failure modes and replays the exported proofs.

For a preinstalled Lean 4.28.0 and cached Mathlib v4.28.0, set LEAN_PATH to absolute colon-separated library directories for Mathlib and its eight dependencies. Exclude all previous LeanCAP builds. With both wheels in an absolute directory WHEELS, replace the install command with

    PIP_NO_INDEX=1 PIP_FIND_LINKS="$WHEELS" bash install.sh --cached

The cached route avoids direct GitHub dependency downloads. See RELEASE.md for test results and limitations.

## Count equilibria in 1.3.0

After installation run

    leancap classify examples130/stommel.json --emit StommelCheck.lean
    leancap classify examples130/pieces.json

The first command checks the two-box Stommel equations for every real forcing value. The second counts distinct solutions of a piecewise rational equation on a closed interval at one fixed level. See [equations, assumptions and output](GLOBAL.md). Use --preview only for unverified exploration.

## Verification changes in 1.2.1

All three verification commands now require --model. Keep a separate copy of your original input. Add --json to obtain machine-readable verification results. See [the output contract](API.md).

    leancap verify rc/rational.fold.json --model rc/rational.json --json
    leancap check-path examples110/hidden.path.json --model examples110/hidden.json --json
    leancap count-path examples110/hidden.path.json --model examples110/hidden.json --json

The last two commands use the same chart with zero attached boxes. Only the last proves a count of two on that chart.

## Irrational and coupled folds

    leancap count-path examples120/mixed.path.json --model examples120/mixed.json -o Mixed.lean
    bash test120.sh

The two coupled equations have two irrational critical coordinates. Read [the worked examples](examples120/README.md) and [the conditions for exact counting](RELEASE.md).

## Count both turns in a single chart

    leancap trace examples110/hidden.json --charts 1 --step 0.02 -o two.json
    leancap count-path two.json --model examples110/hidden.json -o Two.lean

Expect two certified local boxes and an exact critical point count of two. This additional proof is available for [supported polynomial graphs](RELEASE.md). The ordinary check-path command makes no completeness claim. See [worked examples](examples110/README.md) for a harvesting model and an exclusion proof.

## First experiment

Find two folds of a [population model](examples/outbreak/README.md). The preview gives candidates. The verification step checks each proof in Lean.

    source .venv/bin/activate
    bash examples/outbreak/run.sh preview
    bash examples/outbreak/run.sh verify

## Try a continuation

    source .venv/bin/activate
    leancap trace examples10/coupled.json --charts 5 --step 0.02 -o result.json
    leancap check-path result.json --model examples10/coupled.json
    leancap export-path result.json --model examples10/coupled.json -o MyPath.lean
    LEAN_PATH="$PWD:$(cat .venv/lean-path)" lean -o MyPath.olean MyPath.lean

Use fresh output paths. Compare the generated original equations to the intended model. For a single fold use discover followed by verify. See MODEL.md for the grammar, CONTINUATION.md for the numerical algorithm, and V11.md for prior examples.

## Full historical suite

With the environment activated, run **lake env bash verify.sh** after normal installation. For the cached route use **LEAN_PATH="$(cat .venv/lean-path)" bash verify.sh**. This rebuilds 93 modules and runs the audits and regressions, including the dedicated large-system benchmarks. Allow substantially more time and memory than the default engine installation. CI runs this suite on tags and manual dispatch.

## Citation and verification

Cite March Delfin, *LeanCAP*, version 1.3.0, and give the commit and model or certificate you used. See [CITATION.cff](CITATION.cff), [release notes](RELEASE.md) and [hosted checks](https://github.com/marchonmarchon/LeanCAP/actions/workflows/verify.yml).

## License

The original LeanCAP software is licensed under [Apache 2.0](LICENSE). This grant excludes the [manuscript](manuscript/LeanCAP.pdf). Third-party dependencies retain their own licenses. See [NOTICE](NOTICE).
