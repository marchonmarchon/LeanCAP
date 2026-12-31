# LeanDog 2.0.0-rc.1

This candidate freezes the Beta 1 features for evaluation. The stable release
remains unchanged. Use the exact commit shown by the verification run.
The [methods draft](manuscript/LeanDog-RC1.md) describes the evidence limits.

## Install and check

On Ubuntu 24.04 or WSL2 with Ubuntu 24.04, install the prerequisites listed
in the [README](README.md). Download the LeanDog-2.0.0-rc.1 artifact from
the matching Actions run and extract its outer container. From the directory
containing the inner ZIP and SHA256SUMS run the following.

```bash
set -e
sha256sum -c SHA256SUMS
unzip -q LeanDog-v2.0.0-rc.1.zip -d rc1
cd rc1/LeanCAP
sha256sum -c SHA256SUMS --quiet
elan toolchain install "$(cat lean-toolchain)"
bash install.sh
source .venv/bin/activate
leandog --version
work=$(mktemp -d)
leandog bundle examplesBeta/auto.json "$work/check.zip" --lean
leandog review "$work/check.zip"
leandog studio
```

Expect LeanDog 2.0.0-rc.1 and a regenerated stable equilibrium result
with Lean replay. Keep the directory in place after installing. Use a
fresh extraction for another version. No global Python package installation
is needed. The installer requires Python 3.12 with venv, Lean 4.28.0 and
network access for uncached dependencies. An incompatible environment is
left untouched. The web application is local to this installation.

## Release checks

The verification workflow runs the complete library rebuild, proof replay,
negative controls, browser suite, scientific comparisons and language tests.
The archive job independently compares Git objects and permissions, installs
without a repository, reproduces the ZIP and regenerates five Beta 1 packages.
The earlier compatibility check for Alpha 3 remains in place. Only recognized
manifests with matching regenerated outputs are supported. Archive hashes
detect changes relative to a trusted digest. They cannot authenticate an author.

## Independent researcher evaluation

A researcher unfamiliar with LeanDog should work from the candidate ZIP.
Keep the first attempt, including failures, before consulting the walkthrough.

1. Install in a fresh directory. Record OS, tool versions, elapsed time,
   failed commands and any assistance required.
2. Import the Brusselator excerpt in Model. Check the ordering and signs
   against the source. Find the Hopf point for B between 1 and 3 and state
   whether Lean checked the local bifurcation calculation.
3. Compare the Gray–Scott pair, identify the differing parameter, and inspect
   the proposed repair. Explain what the repair establishes about the authors'
   intended values.
4. Check a stable equilibrium, export its evidence and have a second user
   review it on a separate installation. Compare the regenerated statement.
5. Run a survey with one malformed case and one duplicate. Confirm that both
   rows remain in the denominator and the invalid case stays unresolved.

For each task record completion, time, assistance, actual result and any
misinterpretation. Report minimal inputs and exact error messages after
removing private information. An incorrect mathematical claim, acceptance
of tampered evidence, or failure to reproduce a checked result on a supported
fresh installation should block stable release pending investigation.
No human evaluation is implied by the automated test suite.
