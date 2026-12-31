# LeanDog 2.0 Beta 1

Run `bash install.sh` on Linux or WSL with the prerequisites in the
[README](README.md). Activate the environment and run `leandog studio`.
Keep this single-user service on loopback.

## A first investigation

1. In Explore, select **Import equations** and **LaTeX example**. Read the
   equations. The right-hand panel records line numbers, the user-supplied
   locator and the SHA-256 of the original excerpt. Check variable ordering
   and the normalized equations before applying. Later edits can change the
   applied model. The digest describes the original excerpt only.
2. Choose **Apply and explore**. Change the time series coordinate to y.
   Choose parameter B and enter the interval 1 to 3. **Scan 41 values**
   gives sampled Newton roots. Select a point to copy its parameter value.
   Export equilibria as CSV or use the SVG figure. **Find Hopf points**
   uses exact polynomial elimination and local jet tests. For this example
   the result is (x,y,B) = (1,2,2) with a supercritical crossing. The
   calculation runs in Python. See [the normalization](ALPHA3.md).
3. From Explore choose **Choose certificate**, then **Find check**.
   With x = 1/2 and y = 2 the initial state is not an equilibrium. The
   selector records that failure and can propose a short solution box.
   **Inspect proposed input** opens the actual mathematical case for editing.
   **Run selected check** reruns selection and invokes Lean when applicable.
4. Choose **Prepare package** and download the ZIP. Open the ZIP in Review
   to regenerate its contents locally. Review ignores uploaded logs as
   proof evidence. Submit the full input alongside the reported result.

## Selection policy

Automatic selection tries a rotating cubic certificate, an equilibrium
spectrum, a diagonal decay estimate, then a local Picard box. The short
interval starts at the smaller of the requested end time and 1/16 and
can be halved seven times. A selected goal never silently changes to
another question. Failure stays unresolved and suggests a follow-up.
Use **Can I bound the full trajectory?** for a Python interval calculation with
adaptive precision, order and subdivision. Its requested width applies at
the endpoint. Bounds can fail, especially on long time intervals.

The model editor and excerpt importer accept scalar polynomial assignments.
Use explicit products and exact decimal or fractional parameter values.
Declare state order explicitly and write each derivative as dx, dy, etc.
The importer also understands LaTeX dotted derivatives and simple d/dt
fractions. It accepts restricted Python, Julia, MATLAB, R and LaTeX
syntax. Extract selected equations manually from a paper or code listing.
Loops, general source programs, PDFs and implicit products are unsupported.
No third-party source is executed. For discrepancies use the
[Compare and Reconcile walkthroughs](STUDIO.md). Agreement of coefficients
alone cannot establish what an author intended.

## Interoperability and reproducibility

Use **Export solver files** for an applied model. Each ZIP carries a
versioned citation file, exact input and checksums. Model ZIPs contain
a variable order table, numerical CSV and SVG, plus callable floating
point functions. Exact coefficients remain in the JSON. Defaults use
the entered parameter order. Check the order in variables.csv before
passing a replacement vector. Inspect any external code before running it.

| File | Calling convention |
|---|---|
| rhs.py | SciPy-compatible rhs(t, z, p=None) |
| rhs.jl | Out-of-place rhs(z, p, t) |
| rhs.m | MATLAB/Octave rhs(t,z,p), with optional p. Calling rhs() returns the initial derivative and optional initial state and parameters. |
| rhs.R | deSolve-compatible rhs(t,z,p) returning a list |

Hosted tests exercise generated functions at two sets of arguments using
Python, Julia, GNU Octave and R. Octave checks MATLAB-compatible syntax.
No proprietary MATLAB run or external human usability test is claimed.

Selected report fields export to results.csv and results.tex. Parameter
location produces hopf.csv. Review regenerates machine outputs and
replays locally regenerated proofs. It accepts matching packages from
the pinned Alpha 3 manifest when all earlier outputs regenerate identically.
For incompatible versions use the original commit. A checksum does not
prove authorship. Identical cases in a survey share one worker calculation
per request and retain their individual rows and original order.

## Command line

Use a fresh output directory. All writing commands refuse to overwrite.

```bash
source .venv/bin/activate
out=$(mktemp -d)
leandog convert examplesBeta/source.json "$out/model.json"
leandog auto "$out/model.json" "$out/selection.json" --lean
leandog auto "$out/model.json" "$out/flow.json" --goal interval --width 0.00001
leandog integrate examplesBeta/locate.json "$out/hopf.json"
leandog bundle "$out/model.json" "$out/model.zip"
leandog bundle examplesBeta/auto.json "$out/certificate.zip" --lean
leandog review "$out/certificate.zip"
leandog reconcile examplesBeta/diffusion.json "$out/modes"
```

## Reaction–diffusion scope

For two polynomial reactions with diagonal positive diffusion, the
generated proof checks an exact homogeneous equilibrium, its Jacobian J
and strict spectral stability at mode zero. For each nonnegative
eigenvalue k of the negative Laplacian the mode matrix is
J − k diag(D₁,D₂). Lean checks the characteristic polynomial and proves
that no root has positive real part exactly when its determinant is
nonnegative. Strict stability or growth is checked at the supplied modes.
The Schnakenberg example gives determinant 1 − 7k + 10k² and growth
at k = 1/4. At k = 1/5 and 1/2 the determinant vanishes.
Domain eigenvalues, boundary conditions, the passage from the PDE to
modes and nonlinear pattern formation remain outside the proof.

## Independent checks

* Run `python testBeta.py`, `lake env python testBetaProof.py` and
  `python benchBeta.py`. The last script alternates execution order
  against the frozen Alpha 3 implementation on two models. It compares
  the entire RK4 trajectories and multistart Newton scans for equality.
  It times the calculations only. Startup and proof time are excluded.
* [Archived results](benchmarks/scienceBeta.csv) cover all 23 models in
  examples170/corpus. The benchmark uses complex-step derivatives and
  SciPy eigenvalues against 17 growth tests and six real-part enclosures.
  These examples are heavily skewed toward instability. A separate test
  uses 100 each of stable, neutral and growing spectra.
* In a separate Python 3.12 environment with requirements.lock installed,
  add numpy 2.3.5 and scipy 1.17.0. Run
  `python scienceBeta.py /tmp/new-comparison.csv` with an unused path.
  Each state i starts at the archived equilibrium plus i/100 (one-based).
  The time horizon is 1/64. SciPy DOP853 uses at most 1/1024 per step.
  LeanDog uses four order-four Taylor steps at 80 bits with subdivision
  available. The outside column records the maximum coordinate distance
  beyond the box. The regression threshold is 1e-12. All recorded raw
  distances were zero. The solvers have different accuracy goals, so
  these timings are unsuitable for relative speed claims.
* These are short-horizon checks of archived models. The study does not
  replicate 23 papers or validate long-term chaotic trajectories. CI
  separately reruns the earlier journal-source replication jobs.
