# Mathematical scope of LeanCAP 1.9

Run from the installed checkout, with the virtual environment active. Supply a fresh output path each time.

```sh
leancap reconcile examples190/ratio.json ratio-evidence
leancap certify examples190/hopf.json cycle-evidence
lake env python test190.py --lean
```

Both commands accept the same inputs. The evidence directory contains the original input, GlobalCheck.lean, the report, the log and SHA256SUMS. A preview skips verification. In normal mode compilation, kernel replay and axiom checks are mandatory. The mathematical claims are the Lean statements. Review the translation from JSON and the theorem hypotheses before interpreting them. The kernel does not check JSON parsing, report formatting, the search trajectory or the fidelity of a model to a publication.

## Nonlinear parameter reconciliation

Use examples190/islands.json as a template. Numbers in the data are rational strings. Each vary row contains nominal value, low, high and weight. Each monomial contains a coefficient followed by one nonnegative integer exponent per variable **in input order**. Reordering the variables requires reordering every exponent vector. Each band specifies a closed interval for numerator divided by denominator. A strictly positive Bernstein lower bound for the denominator over the full box is required. Limits are 1–3 parameters, 1–5 bands, degree at most four, at most 16 terms per polynomial, subdivision depth 0–10 and at most 96 proof leaves.

1. A feasible point satisfies every constraint simultaneously.
2. A robust box, when reported, has positive width in each coordinate and satisfies every band throughout.
3. The objective is the sum of squared weighted deviations from the nominal values. Bernstein subdivision bounds it from below on surviving boxes. A quadratic certificate can sharpen the bound. A zero gap proves optimality. A positive gap bounds the possible improvement.
4. Two feasible points disprove uniqueness. Failure to find a second point leaves identifiability unresolved. Feasible-set uniqueness and optimum uniqueness differ.
5. Exclusion requires a proof covering the full domain. Search or resource failure is inconclusive.

The islands case has two feasible components. The coupled case has minimum cost 1/2. The ratio case retains a positive gap. The excluded case tests full-domain impossibility. For exact inverses of x² with positive rational target, radical and tie use the square schema. It supports the positive or both signed branches, rational isolation of the positive root and an exact nearest solution. This handles irrational witnesses without rounding them into feasible points.

## Roots and equilibria

The cubic example uses coefficients in ascending order. Interval Newton contracts the bracket with outward rational rounding for 1–12 rounds. The polynomial must have degree 1–4, opposite endpoint signs or an endpoint root, and a strict derivative sign established over the starting interval. The certificate proves existence in the final bracket and uniqueness throughout the initial interval. A decreasing polynomial is negated first.

The chain example counts all distinct real equilibria in a triangular system of 3–8 states. Its scalar polynomial of degree at most eight must split over the rationals. Each subsequent state is a polynomial of preceding states, using the monomial syntax above. The proof checks factorization, the graph representation, injectivity and cardinality. General multivariate polynomial systems remain outside this algorithm.

## Complex spectra

The mixed and defective examples use square rational matrices of order 2–5. SymPy proposes a Jordan basis over the Gaussian rationals. Lean checks the inverse and intertwining identities, characteristic factorization, nonvanishing cofactors and the free coordinates of each eigenspace in that basis. The report counts free coordinates. Distinct eigenvalues are specified exactly. Irrational complex components and uncertain matrix entries require other methods.

## Moving bifurcation families

See transcritical, pitchfork and hopf. The center is quadratic in the parameter, with one ascending coefficient triple per state. The unfolding parameter is rate times displacement from the critical parameter. Rate and saturation are positive. Gain is nonnegative. The scalar models use shifted coordinates and a positive speed factor. The proofs give all equilibrium branches and their linearizations. Center sensitivities and the unfolding derivative are checked analytically.

For Hopf, frequency is positive and twist is nonnegative. With squared radius s about the moving center, radial growth is (1 + gain s²)(unfolding − saturation s), and angular speed is frequency + twist s². The proof supplies the crossing pair and a nonconstant periodic solution above onset, with exact radius and a period. Along differentiable solutions the squared deviation of s from the target is nonincreasing on a convex time domain. This bound alone gives neither global existence nor an asymptotic convergence rate.

LeanCAP/Dynamics.lean also exposes reduced scalar root theorems, positive differentiable gains, radial dynamics with variable angular velocity and a sensitivity identity conditional on differentiated residual data. Arbitrary vector fields require a justified reduction. The CLI does not detect general Hopf points, validate arbitrary numerical cycles or prove stability for general nonlinear systems.

## Validation

The 1,000 seeded exact-arithmetic controls have independent analytic optima or exclusions for translated quadratic shells. They exercise one structured family. The smaller examples are separately replayed in Lean. Negative controls include poles, invalid weights, degenerate crossings, unsupported spectra and false theorem statements.
