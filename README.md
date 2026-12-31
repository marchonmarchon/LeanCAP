# LeanDog 2.0.0-rc.1

*Dedicated to Mosche and Mitzie.*

Given a finite system F(x,p) = 0 and an approximate point, LeanDog can isolate a simple fold or certify a connected union of solution arcs. Python proposes certificates. Lean checks the mathematics of each accepted certificate. See [the v1.0 methods manuscript](manuscript/LeanCAP.pdf) and [the public contract](API.md).

## LeanDog 2.0 RC1

Read the [RC1 installation and independent evaluation guide](RC1.md). This is a prerelease for testing.

Start with the [Beta 1 walkthrough](BETA1.md). Import an equation excerpt, find a suitable check, run a parameter study or export a reproducible solver package.

Read the [Alpha 3 methods and tests](ALPHA3.md) and [Alpha 2 foundations](ALPHA2.md). The historical repository name, Lean namespace and earlier model schemas remain compatible.

After installation run `source .venv/bin/activate` and `leandog studio`. Open the local URL printed by the command. Read the [studio walkthrough and evidence limits](STUDIO.md) for model exploration, source comparison, independent review and batch studies. The stable release remains [1.11.0](https://github.com/marchonmarchon/LeanCAP/releases/tag/v1.11.0).

## New in 1.11

The [mathematical guide](MATH1110.md) gives runnable examples for periodic orbits, return maps, finite equilibrium counts and nonlinear least-squares reconciliation. It identifies the hypotheses that remain for a general differential equation. Exact integer subdivision accelerates scalar root search.

The [reproducibility study](manuscript/Study1110.md) tracks numerical settings in [100 papers](study1110/papers.csv) and examines two forecast discrepancies in a separate R case study. The paired benchmark covers search time and checks 1,000 inputs against the previous algorithm and SymPy.

## Investigations and dynamical certificates in 1.10

Run `leancap investigate investigations1100 reports` after installation. The [guide](MATH1100.md) explains source extraction, automatic generation of reconciliation problems, global counts for coupled polynomial systems, planar crossing and focus tests, and exact periodic trajectories. See the [research manuscript](manuscript/Study1100.md) and [343 recorded comparisons across 105 journal papers](study1100/comparisons.csv). These are static parameter comparisons. The two reduced dynamical cases are separate. Consult the guide for mathematical limits and independent reproduction commands.

## Nonlinear certificates in 1.9

Run `leancap certify examples190/cubic.json cubic-evidence` after installation. The [mathematical guide](MATH190.md) covers nonlinear reconciliation with certified cost bounds, scalar interval Newton, triangular equilibrium counts, rational Jordan bases and moving bifurcation families. These procedures have specific domain and proof limits. An inconclusive search gives no exclusion result.

## Reconcile model parameters in 1.8

Run `leancap reconcile examples180/gray-exact.json results` after installation. The [reconciliation guide](RECONCILE180.md) explains the real parameter domain, weighted minimum, robustness, identifiability and exclusion certificates. Supported constraints reduce to affine inequalities in up to three parameters.

## Compare paper and code in 1.7

After installation, run `leancap audit examples170/chemotaxis.json results` with a new output path. Read `results/report.md` and inspect `results/verified/GlobalCheck.lean`. The [audit guide](AUDIT170.md) covers expression syntax, claims, the two paired examples and 23 benchmark models. The command accepts explicitly transcribed scalar equations. It cannot establish that the source was transcribed faithfully.

## Mathematical verification in 1.6

See [ENGINE160.md](ENGINE160.md) for exact nominal spectra and spectral bounds in up to eight variables, coefficient uncertainty, three exact bifurcation families and batch verification. After installing, run `leancap batch examples160/published results` to check twelve published systems.

## Jacobians and spectral stability

After installation, try `leancap spectrum examples150/decay.json`. Lean checks an exact equilibrium, derivatives in every direction and a claim about all complex roots of the characteristic determinant. See [the spectral guide](SPECTRUM.md) for two and three variables, optional spatial modes and worked examples.

## Two-equation equilibrium counts

Version 1.4 adds automatic elimination for supported pairs of polynomial equations. The [worked competition example](PLANAR.md) has four real equilibria. A box requiring both populations to be between 0.1 and 1 leaves exactly one. See [PLANAR.md](PLANAR.md) for the input grammar, mathematical scope and limits.

## Quick start

Use an **x86-64 Linux** machine. The commands below assume Ubuntu 24.04, Bash and internet access. The first build downloads Lean, Python packages and Mathlib, then builds the LeanCAP engine. You can leave your system Python unchanged.

### Windows with WSL

If you already have Ubuntu in WSL, open its terminal and continue below. Otherwise, run this once in **PowerShell as Administrator**, restart if prompted, then open Ubuntu and finish creating your Linux account.

```powershell
wsl --install -d Ubuntu-24.04
```

Run all remaining commands in **Ubuntu**, including the download. This avoids copying a ZIP from Windows Downloads or building under `/mnt/c`.

### Install and verify on Ubuntu or WSL

This block downloads the development branch and assumes a fresh installation. If you already have the verified source ZIP, extract it and follow the existing checkout instructions below.

```bash
(
  set -euo pipefail
  cd "$HOME"
  mkdir LeanCAP-2.0.0-rc.1
  cd LeanCAP-2.0.0-rc.1
  sudo apt-get update
  sudo apt-get install -y ca-certificates curl git unzip zstd python3.12 python3.12-venv
  export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
  if ! command -v elan >/dev/null; then
    curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
    sh elan-init.sh -y --default-toolchain none
  fi
  git clone --depth 1 --branch development/v2.0 https://github.com/marchonmarchon/LeanCAP.git
  cd LeanCAP
  sha256sum -c SHA256SUMS
  elan toolchain install "$(cat lean-toolchain)"
  lean --version
  bash install.sh
  source .venv/bin/activate
  leancap --version
  leancap classify examples140/competition.json
  leancap classify examples140/coexistence.json
  leancap classify examples130/stommel.json
  bash examples/outbreak/run.sh preview
  bash examples/outbreak/run.sh verify
)
```

Expect Lean **4.28.0** and **LeanDog 2.0.0-rc.1**. The [population model](examples/outbreak/README.md) has two starting guesses. Preview should print approximately

```text
Candidate x = 1.137805201614, r = 0.559525012446
Candidate x = 4.781283795978, r = 0.383970731627
```

Preview only finds candidates. The verification run generates fresh certificates and checks them in Lean. Look for **both** `up verified` and `down verified`. These are local results. They do not establish that the model has exactly two folds.

### Use LeanCAP again

The setup block runs in a subshell. After it finishes, or whenever you open a new Ubuntu terminal, run

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
cd "$HOME/LeanCAP-2.0.0-rc.1/LeanCAP" &&
  source .venv/bin/activate &&
  leancap --version
```

Keep this directory in place. Reinstall after moving it.

### Troubleshooting

| Symptom | What to do |
| --- | --- |
| Directory already exists | For an existing installation, use the commands above. For an interrupted installation, resume at the failed step inside the existing directory. |
| ZIP missing or checksum failed | Use the development checkout and verify SHA256SUMS before installation. |
| Python 3.12 unavailable | On other Ubuntu versions, install [uv](https://docs.astral.sh/uv/getting-started/installation/) and run `uv python install 3.12`. The installer checks `python3`, then `python3.12`, then uv. |
| Lean or Lake missing | Check [elan](https://github.com/leanprover/elan#installation) and the PATH command above. From the project root, rerun `elan toolchain install "$(cat lean-toolchain)"` and check `lean --version`. |
| No activation script or `leancap` command | Check the first error from `bash install.sh`. Once installation succeeds, activate the environment from the project root. |

## Install from an existing checkout and reproduce

Use the development/v2.0 checkout. From the project root with the prerequisites above installed, run

    elan toolchain install "$(cat lean-toolchain)"
    lean --version

Expect Lean 4.28.0. Then run

    sha256sum -c SHA256SUMS &&
    bash install.sh &&
    source .venv/bin/activate &&
    leancap --version

Expect LeanDog 2.0.0-rc.1. In a new shell, run `source .venv/bin/activate` from the project root. To check reproducibility run

    bash rc/reproduce.sh

The installer builds 28 Lean modules sequentially, tests a coupled fold and leaves a project-local executable. Keep this directory in place. Reinstall after moving it. The reproduction script uses a temporary working directory, compares public signatures, regenerates two certificates and two Lean files for the rational fixture, checks failure modes and replays the exported proofs.

For a preinstalled Lean 4.28.0 and cached Mathlib v4.28.0, set LEAN_PATH to absolute colon-separated library directories for Mathlib and its eight dependencies. Exclude all previous LeanCAP builds. With both wheels in an absolute directory WHEELS, replace the install command with

    PIP_NO_INDEX=1 PIP_FIND_LINKS="$WHEELS" bash install.sh --cached

The cached route avoids direct GitHub dependency downloads. See RELEASE.md for test results and limitations.

## Count equilibria in 1.4.0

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

With the environment activated, run **lake env bash verify.sh** after normal installation. For the cached route use **LEAN_PATH="$(cat .venv/lean-path)" bash verify.sh**. This rebuilds 99 modules and runs the audits and regressions, including the dedicated large-system benchmarks. Allow substantially more time and memory than the default engine installation. CI runs this suite on main, tags and manual dispatch.

## Citation and verification

Cite March Delfin, *LeanDog*, version 2.0.0-rc.1, and give the commit and model or certificate you used. See [CITATION.cff](CITATION.cff), [release notes](RELEASE.md) and [hosted checks](https://github.com/marchonmarchon/LeanCAP/actions/workflows/verify.yml).

## License

The original LeanCAP software is licensed under [Apache 2.0](LICENSE). This grant excludes the [manuscript](manuscript/LeanCAP.pdf). Third-party dependencies retain their own licenses. See [NOTICE](NOTICE).
