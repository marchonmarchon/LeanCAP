# LeanCAP 1.6 mathematical verification

From the installed project root, activate the virtual environment and try the following. Pick new paths for output.

    source .venv/bin/activate
    leancap spectrum examples160/hopf.json --emit Hopf.lean
    leancap spectrum examples160/rounding.json --emit Rounding.lean
    leancap spectrum examples160/published/LorenzStenflo.json
    leancap batch examples160/published results

A single run compiles, replays and audits a result before writing it. The optional --preview flag skips verification. The batch command processes all .json files immediately inside the given directory in sorted order. One Lean module uses separate namespaces. It checks each result's axiom list, replays the module and audits its theorem entries. Only then does it create a directory containing GlobalCheck.lean and reports.json. Keep the inputs with the results. Neither command accepts Lean source as a model.

## Enclose a Jacobian in dimensions 2 through 8

Use the field and point conventions of [the spectral guide](SPECTRUM.md), with schema leancap.enclose/1. Each term has a rational coefficient followed by one exponent per state. The limits are twelve terms per component, total degree four and twelve digits per integer in a rational. Coefficients and coordinates are strings. The optional errors matrix has one nonnegative rational string per entry and defaults to zero. This schema does not use an offset.

For example, in examples160/rounding.json the five states decay with coefficient −3 and receive input from the next state with coefficient 1, in a cycle. Each Jacobian entry may vary independently by 1/10, including entries centered at zero. Every eigenvalue of every allowed matrix has real part between −9/2 and −3/2. This implies strict spectral decay throughout that uncertainty box. For this linear model the uncertain entries are the system coefficients themselves.

The Jacobian theorem checks every straight-line derivative at the specified nominal equilibrium. For any real matrix A satisfying |Aᵢⱼ−Mᵢⱼ| ≤ Rᵢⱼ, where M is the proved Jacobian, every complex eigenvalue lies in some disk centered at Mᵢᵢ with radius

    sum over j ≠ i of |Mᵢⱼ| + sum over all j of Rᵢⱼ.

The proof chooses a largest-magnitude component of a nonzero complex eigenvector. The reported interval encloses real parts, not individual eigenvalues. A box crossing zero can be inconclusive. This proof does not track a moving equilibrium or convert arbitrary nonlinear parameter uncertainty into entry bounds.

In dimensions up to five the engine may also propose a positive real eigenvalue for the nominal matrix. SymPy finds an exact polynomial factor of degree at most four and a candidate vector. Lean checks a sign bracket, a coordinate equal to one, and the matrix equation at every real root in that bracket. The output nominal_positive_root applies only to M. Its absence implies nothing about stability. The generic enclosure theorem itself has no dimension limit. The CLI limits bound model size, without guaranteeing every legal input finishes.

## Exact complex spectrum

Run `leancap spectrum examples160/jordan.json`. Setting `"exact": true` on an enclosure also returns `nominal_spectrum_polynomial` in descending coefficient order. Its complex zero set equals the eigenvalue set of the nominal Jacobian M. This is an implicit algebraic description. It does not isolate each complex root, certify algebraic multiplicities or describe the exact spectrum of every perturbed matrix.

For example, the four-state test combines a defective block at −2 with a rotation. The answer [1,4,5,4,4] represents (z+2)²(z²+1), so the distinct eigenvalues are −2 and ±i. For repeated diagonal entries the polynomial can have smaller degree than the characteristic polynomial.

SymPy proposes a Smith decomposition of M−zI over rational polynomials. Lean verifies identities for every complex z. The identity L(z)(M−zI) = p(z)I forces p(z) = 0 at every eigenvalue. Conversely (M−zI)v(z) = p(z)u(z) and w(z)ᵀv(z) = 1 supply a nonzero eigenvector at every zero. The transpose here has no conjugation. Lean does not need to trust the decomposition. This opt-in step can be expensive for dense matrices.

## Cubic coefficient uncertainty

For a monic polynomial z³ + xz² + yz + w, supply three closed intervals for x, y and w, respectively. See examples160/cubic.json and negative.json. The schema is leancap.cubic-box/1 with a coefficients array of three pairs of rational strings. Positive lower endpoints and lower(x) lower(y) > upper(w) certify strict stability. In the 1.7 development branch, a negative upper endpoint of any coefficient or lower(w) > upper(x) upper(y) certifies growth. Nonnegative lower endpoints with upper(w) ≤ lower(x) lower(y) certify Quiet when strict stability was not certified. Quiet permits imaginary-axis roots. Other boxes are rejected as inconclusive. The input intervals must already enclose the coefficients of the desired characteristic polynomial. No mapping from an external model is assumed verified.

## Bifurcation families

Use leancap.normal/1 with field and optional tolerance. One scalar row contains terms [coefficient, state power, parameter power]. Two planar rows use [coefficient, x power, y power, parameter power]. Degree is at most three, with at most sixteen terms per row. Repeated terms are merged in the proposal. Lean proves equality against the original sums. For positive a and b the supported equations are

* Transcritical, x′ = apx − bx². Lean proves both equilibrium branches, their intersection at zero and the opposite branch derivatives with respect to state.
* Supercritical pitchfork, x′ = apx − bx³. Lean proves the root classification and derivatives on the central and outer branches. The two extra equilibria for p > 0 are ±√(ap/b).
* Supercritical Hopf normal form, x′ = apx − y − b(x²+y²)x and y′ = x + apy − b(x²+y²)y. Lean proves the sole equilibrium, directional derivatives, eigenvalues ap ± i, radial identity and a nonconstant 2π-periodic solution of radius √(ap/b) for every positive p.

The tolerance pair [δa,δb] expands a and b into closed intervals centered at their exact inputs. Both lower endpoints must remain positive. The theorem quantifies over all coefficient choices there, using the same coefficient wherever it occurs. This preserves exact normal-form structure. Perturbations that break it, higher-order remainders, arbitrary coordinate changes, general Hopf detection, orbital attraction and uniqueness of cycles are outside this interface.

## Publication benchmark

The twelve inputs under examples160/published use the [dysts benchmark](https://github.com/GilpinLab/dysts/tree/94fb593460b4ebc437c77e681fa06ed0b48b8fb2) at the pinned revision. See William Gilpin, [Chaos as an interpretable benchmark for forecasting and data-driven modelling](https://arxiv.org/abs/2110.05266). Parameters use the stored decimals exactly. The additional theorem LeanCAP.Robust.lorenzOrigin covers every positive sigma, rho above one and arbitrary beta, including both 2.667 and 8/3. These are equilibrium tests. They make no claim about chaos or numerical attractor statistics.

## Local checks

    export LEAN_PATH="$PWD:$(cat .venv/lean-path)"
    python test160.py --lean
    python check_exact.py --lean
    lean AuditEngine160.lean
    lean --run Replay160.lean
    leancap batch examples160 controls

Lean checks the emitted propositions. The JSON translator and the connection between externally published mathematical models and these propositions require separate inspection. Compare each field, point, interval and quantifier with the intended model.
