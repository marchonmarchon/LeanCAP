# LeanDog Studio 2.0 RC1

Read the [RC1 guide](RC1.md) for installation. Use the [Beta 1 walkthrough](BETA1.md) for direct import, automatic selection, solver exports and benchmark scope.

Run `bash install.sh` in the checkout on Linux or WSL with the prerequisites in [README](README.md). Then run

```sh
source .venv/bin/activate
leandog studio --port 8765
```

Open [the local studio](http://127.0.0.1:8765). Stop it with Ctrl+C. Save work before closing. The service accepts only the displayed loopback host and checks origin and a per-session token. Keep it local. It has no multiuser authentication. Calculations use at most two concurrent worker processes, each with a five-minute timeout in the studio. The numerical commands may also run directly in the shell.

## Four walkthroughs

1. **Model research.** Explore opens with the Stuart–Landau oscillator. Use Model to enter equations, parameters, initial values and time. Type multiplication explicitly, using `^` or `**` for small integer powers. Apply the changes. Inspect the trajectory and the time series. Scan mu across zero and click a sample to copy the parameter into the editor. Apply it before preparing a certificate. For the default positive parameter, choose Certify, Stuart–Landau cycle, Build input, then Check with Lean. Inspect the exact field, theorem and log before exporting. Try a Lean solution box to certify a short segment. A shooting window must be chosen for the particular field.
2. **Publication audit.** Compare opens a curated reduction of Gray–Scott kinetics. Preview shows a difference in k. Generate correction uses the range between the two observations, adjusts the left side and targets exact agreement of polynomial coefficients. Edit the bounds and tolerance as needed. A feasible exact match does not establish the authors' intent. A structural discrepancy can require a new parameter. See the chemotaxis repair example. To examine a new pair, enter the DOI, source locators, state names, shared equilibrium and assignment excerpts. Enter one assignment per line, for example `a = 1`, `dx = a*x-y`, `dy = x+a*y`. The parser reads a restricted scalar subset of Python, R, Julia, MATLAB and LaTeX. Julia uses the R reader for shared scalar syntax. The DOI is metadata. The user selects the excerpts and confirms the model. No paper download, PDF interpretation or third-party code execution occurs.
3. **Peer review.** Publish exports the applied case, including its exact input, environment information, report, generated statements, methods text, checksums and applicable logs. Time-series exports also contain trajectory data and a vector plot. Review opens this ZIP or use `leancap review evidence.zip`. It recomputes the analysis, compares the regenerated files and replays locally generated proofs. The result for a proposal may therefore be stronger than the submitted result. Inspect hypotheses and model correspondence manually. Logs are untrusted historical information. Checksums cannot authenticate authors or prevent wholesale replacement. Review requires the same source manifest or matching regenerated evidence from the supported Alpha 3 manifest. The browser accepts uploads up to 4 MB.
4. **Systematic review.** Survey accepts JSON arrays with 1–500 cases. Start with the two supplied cases. Select Preview collection or Run with Lean. Inspect individual entries and export the study JSON for provenance and the CSV for counts. Each failing case remains unresolved. Use `leancap survey cases.json study.json --lean` for the same pipeline outside the browser. Record inclusion criteria separately. A batch of reduced systems is not a full computational replication of the papers.

## What the evidence means

- **Numerical** uses fixed-step RK4 or a 41-value multistart planar Newton scan. Scan colors use the Jacobian trace and determinant. A sampled root can be approximate or spurious. This scan does not establish exhaustive continuation. The existing CLI still handles [certified paths](CONTINUATION.md).
- **Interval** uses integer arithmetic with outward rounding. Taylor integration and section crossings run in Python. These computations are outside the kernel.
- **Unverified proposal** means that the solver has proposed Lean source. No proof has been checked for this input.
- **Lean replay** covers the theorems in the regenerated modules. Lean replays each module and checks axiom dependencies. The interpreter, transcription, search heuristics, file metadata and report formatting remain outside that trust boundary. Source comparison replays the spectra separately.
- **Conditional Lean replay** for a supplied return tube leaves the true return map and derivative enclosures to the user. Always inspect hypotheses, including in other generated theorems.
- **Unresolved** includes missing hypotheses, rejected schemas, unsuccessful searches, ambiguous signs, timeout and failed verification. Only an explicit checked exclusion proves impossibility.

## Scope of new mathematics

All model coefficients are rational strings. A field is a list of equations, each a list of monomials `[coefficient, exponent_1, ..., exponent_n]`. The examples under [examples200](examples200) are executable inputs. Each CLI command below expects a fresh output path.

```sh
leancap certify examples200/picard.json step-proof
leancap integrate examples200/flow.json trajectory.json
leancap integrate examples200/vdp1.json section.json
leancap certify examples200/stuart.json orbit-proof
leancap certify examples200/flip.json flip-proof
leancap certify examples200/circle.json circle-proof
leancap reconcile examples200/search.json nearest-proof
```

### Polynomial flows

For a box of radius r centered at c, each coordinate has magnitude bound |cᵢ|+r and Lipschitz bound 1. Products with respective bounds (a,k) and (b,l) have bounds (ab,al+bk). Taking maxima over the rows gives speed L and Lipschitz constant K. If Lh ≤ r, [the Picard generator](studio/proofs.py) constructs a Lean theorem giving a solution on [0,h] in that box. This consumes polynomial coefficients directly and does not assume solution existence. The theorem by itself does not bound the full Taylor trajectory.

The [Taylor engine](studio/integrate.py) works in 1–8 variables, degree at most four, 16 monomials per row, 48–256 fractional bits and orders 2–18. Before each step it requires strict inclusion of the entire interval Euler image in a trial box. Polynomial smoothness and the first-exit argument give existence through the step. Repeated truncated convolution of the RHS computes the scaled time derivatives. At order p the same recursion over the box encloses the Lagrange remainder coefficient for every component. Endpoint propagation centers the Euler part using an interval Jacobian and retains interval bounds for all higher terms. Integration bisects rejected steps subject to a finite budget. All recorded endpoint fractions are exact representations of the outward bounds.

For planar shooting, the section starts at (x,0) with positive vertical velocity. Over a common time window the solver checks a negative initial height, positive final height and strictly positive vertical velocity for each subinterval. This gives a continuous, unique crossing in that window. Opposite endpoint displacement signs give a periodic orbit. The window need not isolate the first return. A strictly negative upper bound for the integral of divergence implies a transverse multiplier in (0,1) by Liouville's formula. A strict return derivative bound may also establish uniqueness within the bracket. Interval widening can prevent certification.

### Bifurcations, stability and reconciliation

The rotating cubic check recognizes x′=(a−bs)x−(w+ks)y and y′=(w+ks)x+(a−bs)y for s=x²+y². It requires a,b and w+ka/b positive. The period is 2π/(w+ka/b) and the squared-radius variational exponent is −2a. The exact reciprocal-radius invariant applies along solutions with positive radius on the interval. This includes the [published Stuart–Landau example](https://pmc.ncbi.nlm.nih.gov/articles/PMC4066215/) at relaxation and shear parameters equal to one. The transcription and recognition are separate from the Lean proof of the normal form.

The flip input uses x ↦ x³−(1+a)x. It certifies the period-two pair and second-iterate multiplier for 0<a<1. The invariant-circle example rotates by an exact orthogonal matrix and scales by 1+a−s. The squared-radius map has derivative 1−2a at the positive fixed radius squared. These are exact normal-form results. General Hopf, period doubling, Neimark–Sacker and global basin computation for unrestricted input systems remain open.

Projection search tries nominal points, radial projections and small active-set stationarity systems. The numerical solver can miss solutions. Rational reconstruction must pass the exact global growth test of the 1.11 engine before a proof can be generated. A search failure never implies infeasibility.

## Validation

Run `lake env python test200proof.py` and `lake env python test200.py --lean` after setup. The latter uses a separately implemented RK4 return calculation in position and velocity, checks analytic solutions with 80 decimal digits, and exercises invalid data and forged archives. For the live GUI suite install Playwright in a separate test environment, set CHROME to a Chromium or Google Chrome executable and run `lake env python test200browser.py --lean` with that Python package available. See [hosted configuration](.github/workflows/verify.yml).
