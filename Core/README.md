# LeanDog Core · 3.0 RC1

Independent Lean library plus optional transport script. No dependency on the Translator, SymPy, a scientific paper, a notebook or the old engine. This is a deliberately small research baseline. Use the pinned Lean 4.28.0 and mathlib revision in lakefile.toml. The quadratic argument and decimal digit reader are adapted from the Apache-licensed LeanDog Beta 8 Spectral and Ingestion modules. Trusted.lean defines the planar grammar. MatrixCore.lean extends it with the exact matrix grammar.

## A first proof

From this directory, with elan, Lake and access to the pinned dependencies, prepare the project.

    lake update
    lake exe cache get
    lake build Trusted MatrixCore Triangular Batch Lyapunov Growth Neutral Polynomial Rational Enclosure Isolation
    lake env lean Smoke.lean

To request a certificate for an explicit equation use a new destination per run.

    lake env python3 -I verify.py examples/complete.ld stable proof-a
    lake env python3 -I verify.py examples/zero-row.ld growing proof-b
    lake env python3 -I verify.py examples/neutral.ld neutral proof-c
    lake env lean proof-a/Certificate.lean

Each Certificate.lean contains the complete specification and statement. The last theorem specifies a label and a string, given directly or as the rendering of a literal table. Check the prefix for the applicable route, compare the literal or MODEL line with your reviewed file and check the Lean exit status and printed axioms. A JSON receipt alone cannot establish a theorem. The Python script checks input transport and runs Lean. For triangular matrices it proposes an orientation and a witness index. Lean checks both where needed. Invalid input, failure, timeout or an incorrect requested label must not be interpreted as proof of another label. A failed run can leave diagnostic files, but produces no positive receipt.

## Planar input contract

A .ld file holds one ASCII model with single spaces, no BOM, tabs, comments or final line ending. Use printf rather than echo. The planar CLI caps length at 1,024 bytes, 128 tokens and ten digits per integer. The Lean predicate itself is about a String. The CLI accepts a strict transport subset.

    p_num p_den q_num q_den : first_row ; second_row

The point is (p,q). The two rows give x' and y' in order. Read each row left to right with an initially empty stack.

- x or y pushes that coordinate.
- c numerator denominator pushes an exact rational. Denominators must be positive. A minus sign belongs on a numerator.
- + or * combines the two most recent expressions. Exactly one expression must remain per row.

For example, the following field is x' = −3x + 2y and y' = −2x + y at (0,0).

    0 1 0 1 : x c -3 1 * y c 2 1 * + ; x c -2 1 * y +

Negative coefficients express subtraction. Repeated multiplication expresses powers. There is no variable division, approximated decimal, implicit multiplication, external parameter or unspecified row. The grammar has no foreign-language or proposal-file entry point. Do not infer an omitted derivative is zero.

## What the theorems mean

Trusted.sound takes a successful result for a literal string to Trusted.Certified. Its witness must be the model parsed from that very string. Correct requires both real residuals to vanish at the specified point and the stated property of the determinant polynomial of the real partial derivatives. Trusted.derivative proves the directional derivative formula. Trusted.judge_sound connects the rational calculation to that real semantics. Trusted.unique_label rules out two different certified labels for one literal.

- stable means every complex root has strictly negative real part.
- growing means some complex root has strictly positive real part.
- neutral means no positive real part and at least one root on the imaginary axis. This includes defective zero roots. No boundedness or nonlinear conclusion follows from this label.

These are spectral properties of a planar continuous-time linearization. There is no theorem about the fidelity of a transcription, the behavior of an external program, a nonlinear trajectory, units, empirical validity or a paper. The assurance base includes the meaning assigned to this grammar, reviewed Lean definitions, Lean's kernel and the standard axioms recorded by the proof. The distribution, compiler environment and correspondence of the file to the displayed statement require independent checking.

## Exact matrix contract

For x′ = A x in continuous time, the dense route takes one, two or three square rows. Begin with M and a colon. Each entry is a numerator and strictly positive denominator separated by one space. Semicolons mark row boundaries. Separate all tokens by one ASCII space. Use no final newline. The same transport limits apply. These three examples have labels growing, neutral and stable, respectively.

    M : 1 2
    M : 0 1 -1 1 ; 1 1 0 1
    M : -1 1 2 1 0 1 ; -2 1 -1 1 0 1 ; 3 1 4 1 -3 1

The first scalar would decay under discrete iteration. That is a different question. The second matrix has eigenvalues ±i. For the third the eigenvalues are −1 ± 2i and −3. Check the supplied third example from Core with

    lake env python3 -I verify.py examples/matrix.ld stable matrix-proof
    lake env lean matrix-proof/Certificate.lean

The embedded prefix for dense matrices through order three is Trusted.lean, one LF and the contents of MatrixCore.lean after its first import line. Check the combined hash against admission.json. The theorem is Trusted.Exact.CertifiedMatrix on the complete literal. It states the spectral property of the explicit cofactor expansion of det(zI − A). For three rows Lean proves the expansion equals the cubic used in the Hurwitz classification. A neutral result includes a root with zero real part. For instance a nilpotent shear may grow linearly. No estimate of transient magnification or proof that a supplied matrix represents a particular differential equation is included. Larger dense nontriangular matrices, inferred Jacobians and discrete-time tests are outside this route.

## Triangular matrices of any positive finite order

Use the same M format. Include every entry in row order, including all structural zeros. On the triangular route for four or more rows, Lean checks the full square shape and verifies that all entries strictly below the diagonal vanish or all entries strictly above the diagonal vanish. Diagonal matrices satisfy both conditions. Matrices of orders one to three retain the dense proof path. No triangularization, row permutation, tolerance or approximate zero is used.

    M : -1 1 3 1 0 1 4 1 ; 0 1 -2 1 9 1 7 1 ; 0 1 0 1 -1 1 8 1 ; 0 1 0 1 0 1 -4 1

The four diagonal entries are −1, −2, −1 and −4. All are negative, so the label is stable. At least one positive diagonal entry implies growing. Otherwise a zero implies neutral. A neutral spectrum permits unbounded polynomial growth. Large off-diagonal entries can cause transient amplification even for a stable spectrum.

    lake env python3 -I verify.py examples/triangular.ld stable tri-proof
    lake env lean -s65536 tri-proof/Certificate.lean

Trusted.Tri.factor proves the determinant identity with mathlib Matrix.det. Every nonidentity permutation moves some index up and another down, so a structural zero kills its product term. Trusted.Tri.roots identifies exactly the diagonal roots. The statement Trusted.Tri.Certified includes the rendered matrix, nonempty square shape, triangularity, agreement of every entry with the input rows and the claimed spectral property. Check the embedded prefix against the second import line of Triangular.lean, LF, Trusted.lean, LF and the remainder of Triangular.lean after both import lines. Append LF and the contents of Batch.lean after its first import line.

The dimension theorem is general. Certificate generation is resource limited. The CLI and Python remove the planar byte and token ceilings on the triangular route. Each integer still has at most ten digits. Studio accepts files up to 200,000 bytes and local requests up to 240,000 bytes. Lean has a 300-second compilation timeout plus recursion, heartbeat and memory limits. A worksheet, an evaluated label or a failed proof never substitutes for a successful replay. Large inputs can fail even when mathematically valid. Use the original file and inspect the exact certificate, especially when copying a large matrix.

### Replaying a RC1 triangular proof

For orders four and up the final proposition is Trusted.Tri.Certified (render inputTable) with the requested label. inputTable is a list of rows of character-list pairs. A repeated spelling may share a definition. Leading zeroes, minus signs and denominators survive exactly. Each row has a kernel proof tied to its index and the same plan. The chain starts at zero and ends only at the declared order. It requires the same orientation throughout. For growing, a positive diagonal witness suffices. For neutral, every diagonal entry must be nonpositive and the witness must be zero. For stable, every diagonal entry must be negative.

Batch.parsed connects serialization to the existing parser. Batch.unpack establishes dimensions, complete coverage and the entry rules. Batch.sound applies the existing determinant and spectral results. No native_decide is used. The external file is bound by comparing the entire Lean MODEL output to the original ASCII bytes before issuing a receipt. The kernel checks the rendered table. File I/O and this comparison remain in the application trust boundary. An edited receipt cannot substitute for replay.

For a certificate generated locally, check the pinned specification and compare the input after replay. From the prepared Core project run

    lake env lean -s65536 tri-proof/Certificate.lean > replay.log
    python -c "from pathlib import Path as P; print([x for x in P('replay.log').read_bytes().splitlines() if x.startswith(b'MODEL ')] == [b'MODEL '+P('tri-proof/model.ld').read_bytes()])"

Require exit zero, a True comparison, and only propext, Classical.choice and Quot.sound in explicit_model. For external evidence regenerate the proof from the reviewed model with a trusted installation and compare bytes before running supplied code. The row checker reduces peak pressure but large proofs can still exhaust resources. Run one large verification at a time.

## Lyapunov stability for orders 4 through 10

Use the same complete M format. For a nontriangular A in this range, request stable. The Python search requires SymPy 1.14.0 from requirements.txt. Standalone Lean replay requires only the prepared Lean and mathlib environment.

    lake env python3 -I verify.py examples/lyapunov.ld stable lyap-proof
    lake env lean -s65536 lyap-proof/Certificate.lean

The search scales A to an integer matrix B = sA. It solves BᵀX + XB = −I for a symmetric rational X. For stable B, the smallest eigenvalue of X is at least 1/(2‖B‖₂) by evaluating the equation on a unit eigenvector for that eigenvalue. The search subtracts a smaller rational multiple of I before exact LDLᵀ factorization. Clearing denominators gives the hint in field order s, c, b, B, P, L, d.

Lean checks all entries of B = sA, P = bI + Lᵀ diag(d)L and BᵀP + PB = −cI. It requires strictly positive s, c and b and nonnegative d. This makes P positive definite. For each complex root z of det(zI − A), a nonzero eigenvector x gives 2s Re(z) Re(x*Px) = −c‖x‖². Thus Re(z) < 0. Trusted.Lyap.sound proves this for the rendered table, including parser success, dimensions and exact entry correspondence. The search algorithm and the bound used to choose the shift are outside the proof.

For prefix verification prepend the second import of Lyapunov.lean and LF to the triangular prefix, then append LF and the rest of Lyapunov.lean after both imports. Check the MODEL line as above. An unsuccessful search, large denominator, digit conversion limit, timeout or proof failure gives no conclusion. No growing or neutral label is available on this route. Triangular inputs retain their previous checker. The statement concerns the spectrum alone.

## Spectral growth for orders 4 through 10

For a nontriangular continuous-time rational matrix A request growing to prove that some root of det(λI − A) has strictly positive real part. A purely imaginary mode, polynomial growth from a Jordan block or transient amplification alone cannot justify this label. Use the neutral route below for a distinct neutral claim.

    lake env python3 -I verify.py examples/growth.ld growing growth-proof
    lake env lean -s65536 growth-proof/Certificate.lean

Check the exact MODEL bytes and printed axioms as for triangular replay. The growth prefix appends LF and Growth.lean without its import line to the Lyapunov prefix. SymPy supplies untrusted hints. It factors a characteristic polynomial, searches numerically for a disk and computes a vector polynomial modulo a factor. The theorem does not assume this factorization or trust numerical roots.

Lean checks an integer scale s > 0 and B = sA, a Gaussian integer p with real part > 1, and a polynomial q(z) = a + bz + higher powers. An exact coefficient bound proves that z ↦ −(q(z) − bz)/b maps the closed unit disk into itself and strictly contracts distances. Compactness gives a least-displacement point, which must be fixed. A coefficient recurrence proves (B − (p+z)I)v(z) = q(z)u and one coordinate of v is a nonzero constant. Thus (p+z)/s is a characteristic root with positive real part. The certificate records a disk, without claiming a unique unstable mode or the fastest growth rate.

The search uses finite precision and bounded retries. It can miss a valid witness for poorly scaled or closely spaced roots. Failed searches and timeouts are inconclusive. The proof concerns the entered matrix alone.

## Neutral spectra

Use the complete M literal and request neutral. For orders 4–10 outside the triangular route Lean requires nonpositive real parts for every characteristic root and a root with exactly zero real part. A commuting nilpotent correction permits defective cases. A positive definite Gram witness and nonpositive Lyapunov form bound the corrected spectrum. Paired polynomial witnesses for opposite scalings share a root, forcing the original spectrum to meet the imaginary axis. The proof prefix appends LF and Neutral.lean after its import to the growth prefix. This is a statement about eigenvalues. Polynomial growth remains possible.

    lake env python3 -I verify.py examples/axis.ld neutral axis-proof

## Polynomial systems of 3–10 states

Supply one ASCII line, one space between tokens and no trailing newline. Start with P and the state count. Enter the equilibrium in state order as numerator and positive denominator pairs. Follow the colon with one postfix equation per state separated by semicolons. Use x followed by a one-based index, c followed by a rational pair, and binary + or *. Represent subtraction by adding a product with a negative coefficient. Input integers have at most ten digits. The transport ceiling is 8192 bytes and does not guarantee that a proof fits memory or time limits.

    P 3 0 1 0 1 0 1 : x 2 c -1 1 * ; x 1 ; x 3 c -1 1 *

The example has a rotation and one decaying direction. Request neutral. The legacy planar format remains unchanged. The longer packaged example uses a nonzero equilibrium.

    lake env python3 -I verify.py examples/poly.ld neutral poly-proof
    lake env lean -s65536 poly-proof/Certificate.lean

The prefix appends LF and Polynomial.lean after the import to the neutral prefix. Compare the MODEL line byte for byte to the original literal and JAC to the receipt's jacobian without the M prefix and colon. Check the pinned prefix, theorem statement, successful replay and allowed axioms. Python proposes derivatives. Lean verifies the parse, equilibrium, real Fréchet derivative in every direction and spectrum for the very same Jacobian. The claim is local to the explicit linearization. It does not prove nonlinear behavior, validate a translation, or infer a paper discrepancy. Failed searches are inconclusive.

## Rational systems and closed boxes

Use one ASCII space between tokens. Each rational is an integer numerator followed by a positive integer denominator. Integer tokens allow up to ten digits. R and I requests allow 8,192 bytes. Use one-based x indices. Push a constant with c followed by a rational, or a coordinate with x followed by its index. The binary tokens +, * and / consume two operands in postfix order. For subtraction multiply the second operand by c -1 1 before adding. Preserve every original quotient. For example, x 1 x 1 / has a hole at zero even if multiplied by zero.

R takes a dimension from 1 through 10, one rational per point coordinate, a colon, then one equation per state separated by semicolons. The rational.ld literal is

    R 2 1 1 0 1 : c 1 1 x 1 / c -1 1 + ; x 2 c -1 1 * x 1 /

Request stable, growing or neutral. RatField.Certified proves that every denominator stays nonzero in a neighborhood of the supplied point, that the vector field vanishes there at the point, and that its real Fréchet derivative has the reported Jacobian and spectral label. The proof supplies no numerical neighborhood radius. Neutral allows defective blocks. All labels describe the linearization only. The expression evaluator uses total field inversion internally. The separate recursive domain condition is essential to the theorem.

I takes a dimension from 1 through 10, lower then upper rational bounds for each coordinate, a colon and one scalar expression. Bounds are closed and must be ordered. Choose enclosed for an inclusion bound on every value over the entire box.

    I 2 1 1 2 1 -4 1 -2 1 : x 1 x 2 / c 1 3 +

This gives the interval [−2/3, 1/12]. The bounds field contains one pair of exact strings. Natural interval operations use four endpoint products and reverse the reciprocal endpoints when the interval excludes zero. Dependence between repeated coordinates can widen bounds and prevent proofs even for a regular expression.

Choose isolated for dimension one. For example

    I 1 -2 1 2 1 : x 1 x 1 * c -2 1 +

The brackets array contains ordered disjoint closed intervals with exactly one distinct zero each. A successful empty array proves absence of zeros. The proof covers the entire input interval, including endpoints and original denominators. Each leaf either excludes zero by interval evaluation or uses a nonzero enclosure of all secant slopes for uniqueness and the intermediate value theorem for existence in the reported bracket. Cuts cover both children. An explicit repeated factor u u * can reuse a proof for u, including its domain. Multiplicities are unspecified. If elementary isolation fails on a division-free polynomial of degree 1–16 with repeated factors, SymPy may propose its square-free part Q. Lean proves P = QD and Q^m = PE for the explicit input P and a positive integer m. The two identities imply equal zero sets. Lean checks the original domain and proves coverage for Q. The search caps m times the degree of Q at 32. The fallback also admits literal unit divisors and exact rational splits of quadratics, using the same proof obligations. See expanded.ld for an example.

The search tries 10 refinement steps, up to 383 tree nodes and depth 44. A pole anywhere, including a removable hole, prevents certification on that closed interval. A denominator enclosure containing zero may become resolvable by subdivision during isolation. Repeated rational roots with explicit divisions, poorly separated roots, identically zero functions, large terms and excessive resource requirements may return no verdict. No global real-line claim, multivariate elimination, transcendental enclosure or interval stability classification is available here.

## Replay details

R adds the Deriv.Inv import before the polynomial prefix, then LF and Rational.lean after its two imports. I adds LF and Enclosure.lean after its import, and for isolated also LF and Isolation.lean after its import. Compare the prefix digest to admission.json. Re-run the proof using Lean 4.28.0 and the pinned mathlib. Inspect explicit_model, its dependencies and its printed MODEL. Compare JAC for R, or BOXES for I. BOXES starts with the count and reports lower and upper numerator-denominator pairs separated by semicolons between boxes. A count of zero has no pairs. Compare those exact rationals against the receipt. The model bytes, proof and compile log belong together. Never rely on an imported JSON success flag.
