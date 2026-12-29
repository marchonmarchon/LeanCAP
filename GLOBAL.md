# Global equilibrium counts in 1.3

Run from the installed checkout with its virtual environment active. The two schemas have different quantifiers.

    leancap classify examples130/stommel.json --emit MyCheck.lean
    leancap classify examples130/pieces.json
    leancap classify examples130/endpoints.json --preview

The default checks a generated theorem, checks its axiom report and replays the generated module. Output is JSON. Only `lean-replayed` signals success. Preview produces an unverified prediction. The optional output path must be new. For external review compare `GlobalCheck.result` and the definitions it references with the equations of interest. The Python translation and JSON output are outside the Lean kernel.

## Two-box family, all real levels

`{"schema":"leancap.stommel/1","A":"3","b":"3/10"}`

The schema fixes the equations. For each real p, count distinct real pairs (T,S) satisfying both

    T (1 + |T-S|) = A
    S (b + |T-S|) = p.

The command accepts positive rational A,b satisfying A(1-b)>b. Use integer strings or fractions with a positive denominator, up to 12 digits per component. The denominator has no leading zero. Duplicate and unknown keys fail.

For q=T-S, T=A/(1+|q|) and S=T-q. Substitution gives p=F(q)=(T-q)(b+|q|). The inverse keeps the sign of q. In Lean, reduction proves equality of the original solution set and the image of the scalar roots. countTransfer proves their sizes agree. The definition of states counts all real equilibria without additional physical constraints.

The positive peak c solves (b+2c)(1+c)^2=A(1-b). The generated theorem encloses c and its height, proves uniqueness of the positive peak equation root and proves the five cases in regimes. The lower threshold L=A b occurs at the absolute-value join q=0. It is a corner. The upper threshold U=F(c) is the smooth maximum. This count theorem uses monotonicity, without asserting a differential fold certificate, dynamical stability or time-dependent tipping.

| Forcing | p < L | p = L | L < p < U | p = U | U < p |
|---|---:|---:|---:|---:|---:|
| Distinct pairs | 1 | 2 | 3 | 2 | 1 |

For the supplied example L=0.9 and U is approximately 1.2201153172. The JSON field upper gives inclusive rational bounds. Equality means equality to the exact U. A rounded decimal can be on either side. The open interval peak_q brackets c. Counts use the column order above. The exact.json fixture has c=1/2 and U=25/12.

## Piecewise rational graphs, one fixed level

Each piece specifies N(x)/D(x) by coefficient lists from constant through leading coefficient. Use signed rational strings. A valid state satisfies D(x) ≠ 0 and N(x)/D(x) = level. Denominator zeros stay excluded even after cancellation. The domain is the closed interval from first to last cut. At internal cuts the piece on the right owns the point. Inputs can be discontinuous.

In pieces.json, the first piece is (x+2)(x+1)^2/(x+2) on [-3,0). The second is x³−2x on [0,3]. The roots at level zero are −1, 0 and √2. The hole at −2 contributes nothing. The repeated root at −1 counts once.

Python removes repeated factors and common poles, predicts counts by Sturm variations and subdivides. Lean checks polynomial identities for the reduction, including coprimality. On each open subinterval it proves a constant sign or a unique crossing. A crossing uses opposite endpoint signs and a positive divided difference, expanded in nonnegative interval gaps. Split points are counted separately. The final theorem counts the original predicate over the entire closed domain. The search algorithm itself has no correctness theorem. In search_intervals, equal endpoints indicate exact points and unequal endpoints indicate open intervals. Only the total is stated by the final theorem.

Limits are eight pieces, seven coefficients per polynomial and finite strictly increasing rational cuts. Identically zero residuals or denominators, oversized reduction witnesses and exhausted subdivision or proof budgets may fail. Failure gives no count. Automatic elimination for arbitrary coupled systems and all-level classification of arbitrary rational functions remain open development work.

## Reproduce

    source .venv/bin/activate
    lake env python test130.py --lean
    lake env bash verify.sh

The first test checks the generated fixtures, independent signed-cubic root counts, invalid inputs and rejection of an intentionally incorrect theorem. The full suite also rebuilds the library, audits theorem dependencies and replays the classification module. Run in a trusted checkout with pinned tools. Release checksums provide integrity relative to the manifest, not authentication.
