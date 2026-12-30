# LeanDog 2.0 Alpha 3

After installation, activate the virtual environment and run `leandog studio`.
The Alpha 3 menu contains eight editable examples. Preview creates proposals.
Check with Lean compiles a new proof, replays the kernel and checks the
axiom inventory. Python calculations display their own evidence level.
An exported archive contains the exact input and the regenerated report.

## Quick start

Use a fresh output directory for each run.

```bash
source .venv/bin/activate
out=$(mktemp -d)
for name in bautin cusp ricker floquet; do
    leandog reconcile "examples203/$name.json" "$out/$name"
done
for name in brusselator coupledHopf lift rational; do
    leandog integrate "examples203/$name.json" "$out/$name.json"
done
```

### Local Hopf analysis

In the Brusselator example change `"point": ["1","2","2"]` to
`"point": "auto"`. The polynomial search solves the equilibrium equations
and trace condition simultaneously. In three states the characteristic
polynomial is λ³ + a₁λ² + a₂λ + a₃ and the search adds a₁a₂ = a₃.
A lexicographic Gröbner basis supplies candidates. Only isolated rational
solutions within the input limits are considered. Nonisolated systems
and unsupported candidates may go unresolved. Automatic location is
limited to degree four in two or three states.

At a supplied point, use two to six state coordinates in order x, y, z,
u, v, w followed by the scalar parameter p. A field is a list of prefix
expression trees with rational strings, binary +, − (ASCII minus), *,
or unary inv, exp, log, sin, cos. At the evaluation point exp, sin and
cos arguments must be zero, log arguments one, and denominators nonzero.

LeanDog computes third-order jets in exact arithmetic. It requires a
simple imaginary pair with rational squared frequency and a strictly
stable complement checked by Hurwitz determinants. It differentiates
the equilibrium equation for the moving branch and includes that motion
in the crossing speed. For Jacobian A, right vector q, left row l with
lq = 1, and derivative tensors B and C, the normalization is

```text
h11 = −A⁻¹ B(q,conj(q))
h20 = (2iωI−A)⁻¹ B(q,q)
l1  = Re[l (C(q,q,conj(q))+2B(q,h11)+B(conj(q),h20))] / (2ω)
```

The eigenvector is recorded because the coefficient magnitude depends
on its scale. In two states a separate polynomial energy calculation
checks the focus sign. The Brusselator gives crossing rate 1/2 and
l1 = −3/4 in the recorded convention. These are Python algebra checks
of local Hopf hypotheses. They supply neither a Lean proof of the general
Hopf theorem nor a size bound on the emerging orbit.

### Exact curves and Floquet modes

For `leandog.floquet/2` enter a polynomial field in two to four variables
and a periodic curve C(u,v) with u = cos(ωt), v = sin(ωt). Monomials are
[coefficient string, exponents ...]. The search solves for rational λ and
polynomial vectors P of degree at most four satisfying

```text
DF(C)P − ω(u∂v − v∂u)P = λP   modulo u² + v² − 1.
```

It requires all discarded coefficients to vanish and the columns at
(1,0) to have full rank. Lean checks the orbit, each derivative along
the field direction exp(λt)P, independence at zero and the mode factors
over one stated period. The example yields 1 and exp(−4π).
The user supplies the curve. Complex modes, generalized eigenvectors
and general numerical orbits are outside this certificate. A returned
period may be a multiple of the least period.

### Two-parameter families and exponential maps

* **Bautin** uses s = x² + (y − cx²)². In coordinates (x,y − cx²)
  the angular speed is ω and s′ = 2s exp(−ks)(a+bs−s²)/(1+hs).
  Input offset e chooses a = e² − b²/4. The positive roots b/2 ± e
  produce periodic solutions. Lean checks the double-root locus,
  the two-root factorization, the sheared solutions and their scalar
  transverse variational equations. At b = 2, e = 1/2 the two factors
  lie on opposite sides of one. The stability labels summarize the
  linear test. A unit multiplier alone does not establish stability.
* **Cusp** uses x′ = a + bx − x³. Supply three rational roots summing
  to zero, including multiplicities. Lean checks the full equilibrium
  set, derivative, fold parametrization and factorization on the fold.
  The two families are normal forms. No automatic reduction from an
  arbitrary two-parameter system is claimed.
* **Ricker** sets f(x) = x exp(p(1−x)). Choose a rational ratio r > 1.
  Lean checks the distinct points 2/(1+r) and 2r/(1+r) and the second
  iterate derivative at p = (r+1)log(r)/(r−1).

### Nonpolynomial integration and return maps

The lift example solves x′ = exp(x), x(0) = 0 by adjoining y′ = y²,
y(0) = 1. Features append exp, paired sin/cos, reciprocal, or paired
log/reciprocal coordinates in declaration order. The initial arguments
follow the same exact-value restrictions as the jets. The resulting
system must fit the Taylor engine's eight-state, degree-four limits.
The report encloses the lifted polynomial solution using Python integers.

The rational oscillator takes the numerator field N from the section input
and solves dx/dt = N(x)/D(x) via dx/dτ = N(x), dt/dτ = D(x).
Every trajectory tube must give a strictly positive lower bound for D.
Window and section cover times use τ. Physical period bounds integrate
lower and upper clock estimates including the uncertain crossing step.
The return map on the section is unchanged by the positive time change.
At a planar periodic point the transverse multiplier is the exponential
of the divergence integral of N in τ. The two-sided estimate uses
a rational exponential series with a geometric tail and directed repeated
squaring. The rational example has physical period 4π and multiplier
exp(−4π). These bounds and van der Pol shooting remain Python results.

## Reproduction and performance

```bash
python test203.py
python bench203.py
lake env python test203proof.py
python test200.py
CHROME=/path/to/chrome python test200browser.py
```

The tests include independent Cartesian variational integration, closed
forms, adverse inputs and altered Lean conclusions. The paired benchmark
uses the frozen Alpha 2 engine, 10,000 interval products and 301 steps per
model at order 9 and 96 bits, alternating execution order. It requires
identical endpoints, tubes and speeds. The new engine precomputes
convolution indices and coefficient scales and avoids allocating Taylor
jets during first-order field evaluations. Timing covers a warm integration
step only. See the workflow log for machine-specific timings.
