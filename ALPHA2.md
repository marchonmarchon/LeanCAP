# LeanDog 2.0 Alpha 2

LeanDog is the new user-facing name. The repository, LeanCAP namespace,
legacy leancap command, older schema identifiers and historical citations stay
compatible. Use Python 3.12, run bash install.sh and activate .venv/bin/activate.
Run leandog studio and open an example. Inspect the input before replay.

## What the four new proof generators establish

Run the following from a checkout with the pinned Lean environment. Use
fresh output directories. Each command generates Lean from exact rational
input, compiles it and runs the kernel replay and axiom audit.

```bash
for name in track forced energy logistic; do
    leandog reconcile examples202/$name.json /tmp/LeanDog-$name
done
```

* **track** constructs a finite chain of solution arcs for autonomous
  polynomials. Each arc starts at the previous endpoint. A Taylor predictor
  shifts the Picard problem to its residual, and polynomial norm and
  Lipschitz estimates enclose the error. The van der Pol example at μ = 1
  starts at (2,0). After two steps of 1/32, the maximum coordinate error
  around the reported center is at most 0.000693614693. This finite-time
  result leaves periodicity open.
* **forced** proves existence of a nonconstant unit-period response to
  x′ = q t (1 − t) − a x − b x², with phase restarted every unit interval.
  Bernstein bounds verify Taylor barriers and the two opposite return
  inequalities. In the example x(0) lies between 0.07 and 0.10. For
  comparisons staying above −1 throughout the unit interval, the squared
  distance after one period is at most 10/11 of the initial squared
  distance. Uniqueness applies in that region.
* **energy** searches for positive diagonal weights by cancelling terms
  with odd exponents and checking coefficient signs. In the example
  exp(2t)(x²/2 + y²) is nonincreasing along every globally defined solution.
  Global existence is a hypothesis. Search failure says nothing about
  alternative Lyapunov functions.
* **logistic** isolates a scalar polynomial cycle by rational interval
  inclusions, IVT and a derivative bound. The example at r = 3.2 has least
  period two, absolute multiplier below 0.162 and uniqueness in the
  starting interval. A floating seed only suggests the itinerary. Search
  accepts periods 1–16 and degree at most five. Repellers may be missed.

## Interval calculations and limits

Choose Variational equation or Adaptive precision in Studio. The former
integrates the state and columns of the fundamental matrix together for
one or two states. The latter retries up to five times, increasing order,
step count and precision until the endpoint meets the target width.
Planar shooting also reports whether earlier returns through half the
return time were excluded and whether the return derivative bound implies
uniqueness within the bracket. Read unresolved fields literally. These
interval calculations rely on Python arithmetic and model transcription.
They do not give a Lean proof of a van der Pol cycle.

General Hopf and codimension-two continuation, arbitrary periodic shooting
in Lean, global invariant manifolds, general PDE certification and general
nonpolynomial dynamics remain outside these additions.

## Reproduction

```bash
python test202.py
python bench202.py
lake env python test202proof.py
```

The first test uses separate RK4, exact residual samples, grid checks and
closed-form solutions plus invalid inputs. Sampling is a cross-check.
The last test requires acceptance of the four original proofs and rejection
of a changed claim in each. The benchmark compares the frozen Alpha 1
Taylor step with shared polynomial products, sparse differentiation and
dyadic scaling. It checks 10,000 signed products and 301 paired steps per
model at order 9 and 96 bits, alternating execution order. Local median
step times in microseconds for one run were 402 to 196 (van der Pol),
1082 to 441 (unit cycle) and 1213 to 492 (sheared cycle). Timing varies
by CPU. These numbers exclude proof checking, search and UI overhead.
