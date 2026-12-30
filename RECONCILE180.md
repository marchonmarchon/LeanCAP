# Certified parameter reconciliation

Use a fresh output path with an installed LeanCAP checkout.

    leancap reconcile examples180/gray-exact.json results
    cat results/report.json
    (cd results && sha256sum -c SHA256SUMS)

The input, generated GlobalCheck.lean, verification log and report travel together. To reproduce, run the same command on results/input.json with a different output path. The --preview option skips all Lean checks and marks the proposal unverified. A failed command or a rejected input gives no evidence of infeasibility.

## Scope

The domain is a closed box in one to three real coordinates. All endpoints, nominal values and weights are rational. Each entry in vary is [nominal, lower, upper, weight] in that order, using strings. Weights must be positive and may encode units or reciprocal scales. A nominal point may lie outside the allowed domain. The objective is the sum of the squares of the weighted parameter changes. Coordinates in the report and Lean source follow the order printed under parameters. The source string is a human provenance label.

Choose one target in a leancap.reconcile/1 JSON file.

* **bands** takes one to eight triples [lower, expression, upper]. Expressions in the parameter names use the scalar Python subset of AUDIT170.md. Equal bounds impose equality. See weighted.json and three.json.
* **audit**, **adjust**, **tolerance** embed a leancap.audit/1 comparison, select left or right for correction and set the maximum absolute difference of each monomial coefficient. Vary names and nominal values must agree with the selected side. A zero tolerance asks for polynomial identity for all real states. A positive coefficient tolerance is unit-dependent and gives no trajectory error bound. The paired audit must pass nominal input validation. A changed field need not preserve the equilibrium for a positive tolerance.
* **quiet2** takes a real two-by-two matrix in row-major order as four expressions. Lean checks the characteristic polynomial identity and proves that the box and the absence of roots with positive real part are exactly the feasible set. Imaginary-axis roots are allowed. The supplied matrix's derivation from a model requires independent checking.

All resulting conditions must be affine in the adjustable parameters after expansion, with at most 24 inequalities including the domain. The parser uses the bounded grammar of audit170.py. For quiet2 only the trace and determinant need to be affine. The optimizer enumerates independent active constraints, projects onto their affine intersections in the weighted metric, and considers admissible projections and vertices. Lean does not need to trust enumeration completeness.

## Reading a certificate

1. **Feasibility.** feasible checks a specific point against fits. For a nonempty box the nearest point and attained squared cost are included.
2. **Robustness.** robust proves the entire stated closed box feasible. Its center is the vertex mean, which can differ from the nearest point. positiveWidth certifies a positive radius. A null robust_box means no full-dimensional neighborhood was certified. A unique exact solution cannot have such a neighborhood.
3. **Minimality.** projection bounds every feasible cost below by the reported cost plus the squared weighted distance from the proposed minimizer. minimal derives the global inequality. This also rules out equally near distinct points for positive weights.
4. **Identifiability.** identifiable proves every feasible point equals the supplied point. Otherwise alternative gives a second feasible point with a provably different coordinate. Parameter uniqueness is stronger than optimizer uniqueness.
5. **Impossibility.** impossible excludes every real parameter vector in the stated search domain. This is a separate outcome, incompatible with feasibility.

The emitted statements are compiled, kernel-replayed and checked for axioms outside propext, Classical.choice and Quot.sound. Read fits and cost to verify the encoding. For paired audits residual lemmas relate emitted expressions to coefficient differences. At zero tolerance exactFit proves equivalence to identity on all real states within the domain. Source transcription, parameter choices, physical assumptions, parsing and mapping from JSON to Lean remain external. The solver does not recover author intent or fit images. Open constraints, general nonlinear parameter optimization, discrete choices and arbitrary simulation objectives are outside this release.

## Reproducible examples

* **Gray–Scott.** At fixed feed 0.06230, matching the code kinetics by varying the paper kill rate in [0.06,0.065] gives 0.06258 uniquely. With coefficient tolerance 0.00001 the nearest rate is 0.06259 and the whole interval [0.06257,0.06259] fits. Requiring k ≥ 0.06260 precludes an exact match. The diagonal kinetic Jacobian at (1,0) is quiet across the original box, so that observation alone does not identify k. See gray-exact, gray-band, gray-excluded and gray-quiet.
* **Chemotaxis.** At fixed v = 4/5, w = 25/2, q = 1, changing e in [0.01,1] and sensitivity in [0,5] cannot match the corrected matrix. This freezes the base state and is not a moving-equilibrium calculation. In chem-repair a hypothetical multiplier m in [0,1] on both disputed products recovers exact agreement uniquely at 1/20. At zero sensitivity the other mode is −1. For the remaining two-by-two block the nearest quiet multiplier to 1 is 5681/110000. That boundary has zero trace and positive determinant. It is not strict decay. See chem-original, chem-repair and chem-quiet. The multiplier is a structural edit to the archived family.
* **Controls.** weighted has infinitely many feasible points and nearest pair (4/5,1/5). three projects onto a simplex face and checks a positive-volume feasible box.

The paired source locators are in the JSON and [v1.7 audit guide](AUDIT170.md). To run rejection tests, independent rational evaluations, proof replay and five deliberate proof mutations, use the activated environment and run `lake env python test180.py --lean`.
