# Model and certificate format for LeanCAP 1.6.0

Use examples10/coupled.json as the template. Every field is required and additional or duplicate fields are rejected.

| Model field | Meaning |
| --- | --- |
| schema | leancap.model/1 |
| states | Nonempty ordered list of distinct identifiers |
| parameter | One further distinct identifier |
| equations | One expression per state, each interpreted as equal to zero |
| seed | State approximations in order, then the parameter approximation |

Identifiers start with an ASCII letter and contain only ASCII letters, digits and underscores. A scalar literal is a JSON integer or a signed decimal or fraction in a string, such as "-0.23" or "2/7". The denominator is a positive integer. Bare floating point numbers, scientific notation and implicit multiplication are unsupported. Expressions consist of literals, identifiers, ["+",a,b], ["*",a,b] and ["exp",a]. Subtract by adding a product with −1. Expand powers as products. The exponential argument must have denominator one in the structural conversion, even when a symbolic simplification could remove a denominator. Its interval must lie in [−2,2] at every checked evaluation.

For each equation the generator computes an integer expression and a positive denominator. At a sum it takes the least common multiple, at a product it multiplies denominators. Lean checks the scaled identity by ring arithmetic against a second rendering of the original rational expression, proves each scale nonzero and proves equivalence of zeros. Compare the original definition with the intended equations and review the coordinate order. Parsing JSON and rendering that definition have not themselves been formalized. The fingerprint ties the certificate to a specific input including the seed. Always pass --model to compare against a separate copy. A fingerprint alone cannot establish that a model is the one intended.

## Search

The numerical solver uses 90-digit mpmath arithmetic and symbolic differentiation of a closed expression grammar using SymPy. The final right singular vector of the state Jacobian at the seed orders the normalization candidates by component magnitude. For each pivot k it tries up to 30 Newton iterations on

    F(x,p) = 0
    D_x F(x,p) v = 0
    v[k] = 1.

A small residual triggers an inverse calculation and independent integer interval check. Search can converge far from the seed. Inspect the box. If a nearly singular derivative, domain error or failure to converge prevents verification, change the seed, units or equations and retry. The algorithm is local and incomplete.

## Certificate

| Field | Meaning |
| --- | --- |
| schema | leancap.fold/1 |
| model | The complete model |
| sha256 | SHA-256 of sorted compact JSON with ASCII escaping |
| pivot | Zero-based index k in the state block |
| center | 2n+1 signed integers in order x, v, p |
| inverse | Square integer matrix in row order for the scaled augmented equations |
| radius | Positive integer |

The center, inverse and radius use the common denominator 2^256. Discovery currently proposes radius 2^−80. The independent verifier computes mixed directional derivatives with outward rounding, bounding exp by degree 96 Taylor sums at the two endpoints. The remainder is below 8·2^97/97! < 2^−256. It checks the preconditioned residual against r/4 and the maximum absolute defect row sum against 1/2.

Lean computes its own derivative expressions and interval bounds using its verified fixed-point arithmetic. It checks the inequalities by kernel reduction. The verify command then reads the newly compiled module, imports its dependencies at trust level zero with the target absent and replays the declarations. AuditGenerated.lean checks all generated theorem entries and requires the fold proof to use the translation, numeric check and general fold theory. Dependencies are restricted to propext, Classical.choice and Quot.sound. This uses Lean's kernel again, not a second proof assistant.

For single folds use verify with --model. For atlases use check-path or count-path with --model. Export creates source and inspect checks the Python inequalities. A single fold proof establishes neither completeness nor traversal. Treat large inputs as resource intensive and review equations before spending time on kernel checks.

For the additional classification inputs leancap.stommel/1 and leancap.pieces/1 see [GLOBAL.md](GLOBAL.md). These inputs belong to classify only.

LeanCAP 1.4 adds [planar polynomial systems](PLANAR.md) to classify.

The additional spectral and family formats are specified in [ENGINE160.md](ENGINE160.md).
