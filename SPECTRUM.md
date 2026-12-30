# Verifying a linearization

Start with a continuous-time polynomial vector field in two or three real variables and an exact rational equilibrium. For example, the equations x′ = 1 − x² and y′ = x − y have an equilibrium at (1,1). The two eigenvalues there are −2 and −1. Run from the installed repository root.

    source .venv/bin/activate
    leancap spectrum examples150/decay.json --emit Decay.lean
    leancap spectrum examples150/rotation.json
    leancap spectrum examples150/growing.json

The first run should return Stable, the second Quiet and the third Growing. The output path must be new. Add --preview to generate a proposal without Lean. Only a successful default run with status lean-replayed indicates a checked theorem.

## Input

```json
{"schema":"leancap.spectrum/1","point":["1","1"],
 "field":[[["1",0,0],["-1",2,0]],[["1",1,0],["-1",0,1]]]}
```

Each row sums terms [coefficient, exponent of first state, exponent of second state, …]. An empty row represents zero. Supply one row per coordinate. Each exponent must be a nonnegative JSON integer. Each term has degree at most four, with at most 12 terms per row. Use rational strings with at most 12 digits per component and positive denominators. The optional offset field is an n by n array of rational strings. It adds a fixed matrix to the Jacobian after differentiation. Omitting it adds zero. Unsupported or resource-intensive inputs can fail. A failure gives no conclusion.

## What a proof says

Open the emitted theorem and compare f0, f1 and, where applicable, f2 to the source. Equilibrium means every component vanishes at the supplied point. Jacobian specifies the derivative along every straight line through that point. P is the explicit two- or three-dimensional cofactor expansion of det(z I − (J + offset)). The characteristic theorem identifies this complex polynomial with the reported monic coefficients in descending order, omitting the leading one. The result combines equilibrium, derivatives and the spectral claim.

* Stable proves every root has strictly negative real part.
* Growing proves some root has strictly positive real part.
* Quiet proves every root has nonpositive real part. This weaker claim permits a zero real part. It does not assert bounded solutions for defective eigenvalues.

These are spectral statements. No nonlinear stability, PDE derivation, individual eigenvectors or uniqueness of the equilibrium follows from this command alone. The Python translator emits literal expressions. The parser and correspondence to an external paper remain outside the kernel. Compare the source and the theorem, especially the order of variables and signs of the offset.

## Chemotaxis example

See [the article](https://doi.org/10.1007/s11538-023-01225-5), Eqs. 3 and 14–20, and the [authors’ matrix](https://github.com/mileknz/RD_chemotaxis/blob/f42990fb637aff545ce4479abe07225b78cc620b/Fig9_eigenvalues.m). The examples use the linear analysis assumption of large packing density. For squared frequency q, add −q to each diagonal and χq to row one, column two. The first reaction component is zero. The cell density is conserved in the zero mode.

| Input | e | χ | q | Claim |
|---|---:|---:|---:|---|
| uniform | 1/20 | 0 | 0 | Quiet |
| damped | 1 | 0 | 1 | Stable |
| growing | 1/20 | 5 | 625 | Growing |

The separate module LeanCAP.Chemotaxis proves the derivative formulas, the effect of the missing factor, a bound for the archived matrix, the corrected no-chemotaxis bound, and growth comparisons for χ = 4, 5 and 20. The proof uses the large-domain linear symbol as defined. It does not derive spatial Fourier decomposition or prove a claim about the nonlinear trajectories.

## Recheck

With Lean on PATH and the environment active, run these commands after installation.

    export LEAN_PATH="$PWD:$(cat .venv/lean-path)"
    python test150.py --lean
    lean AuditSpectral.lean
    lean --run ReplaySpectral.lean

The test suite checks five examples, edited-proof failures, parser errors and 80 deterministic symbolic comparisons. AuditSpectral checks all theorem entries in both new modules. ReplaySpectral replays their declarations against the imported dependencies.
