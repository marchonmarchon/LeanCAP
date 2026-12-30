# Auditing polynomial models

Run these commands from the installed project with the virtual environment active. Use fresh output paths.

    leancap audit examples170/gray-scott.json gray
    leancap audit examples170/chemotaxis.json chemo
    leancap batch examples170/corpus corpus
    (cd gray && sha256sum -c SHA256SUMS)

The paired command reads one JSON file. Start with either example. Give the DOI, two or three ordered state names, a common equilibrium as rational strings and two sides called left and right. Each side needs a source locator, a language, a dictionary of parameter strings and one scalar right-hand side per state. Parameter names must be distinct from state names. Use the same name for the same quantity in both sources. Record equation numbers, code revisions, units, transformations and any scaling in the source locator. Keep parameters in the cited source's units.

## Expression input

| Language | Example |
|---|---|
| python | -B**2*A + f*(1-A) |
| matlab | -B.^2.*A + f.*(1-A) |
| r | -B^2*A + f*(1-A) |
| latex | `-A \cdot B^{2} + f \cdot (1-A)` |

Only scalar arithmetic is parsed. Extract the right-hand sides first. Use explicit multiplication, ASCII names, parentheses, fixed decimals or integer fractions and constant nonzero denominators. LaTeX also accepts braced fractions and times. No calls, indexing, implicit products, whole scripts, PDF extraction, conditionals or arrays. The MATLAB subset assumes scalar operands. Exponents are nonnegative integer literals up to four. Source limits include 512 characters per expression and 12 parameters. The underlying spectral format limits each substituted component to 12 terms of total degree at most four and rational components to 12 digits. Unsupported inputs can fail. An error gives no mathematical conclusion.

## Interpreting the evidence

Read report.md for the direction of subtraction and the local classification. report.json adds parameter changes, symbolic and substituted differences, matrices, and characteristic coefficients. The models directory contains the exact inputs to the spectral generator. verified/GlobalCheck.lean contains the normalization and difference identities in ModelComparison and the individual results under the namespaces listed in verified/reports.json. Compilation, kernel replay and an axiom audit must succeed before verified output is written. With --preview, no theorem is checked. Keep the input and SHA256SUMS with the report. The hashes detect changed files when compared to a trusted copy.

Stable means every root has strictly negative real part. Growing means at least one has positive real part. Quiet permits imaginary-axis roots. A changed label concerns the named linearization. An unchanged label does not establish identical trajectories, a unique equilibrium or an unchanged scientific conclusion.

For three states, an optional ranges object on either side maps a parameter to a closed interval of two rational strings containing its nominal value. Unlisted parameters stay fixed. The equilibrium must remain an identity as the ranged parameters vary. Python encloses the expanded characteristic coefficients by rational interval arithmetic. Dependency overestimation can produce Inconclusive. Lean checks the resulting cubic box statement. The parameter-to-box calculation, symbolic summary, provenance and correspondence to the publication and source code require external review. The nominal Lean identities concern the emitted expressions. They cannot validate human transcription.

## Two direct comparisons

* [Gray–Scott, Figure 3](https://doi.org/10.1371/journal.pcbi.1011589) and [the Python defaults](https://github.com/AlexDR1998/NCA/blob/d8d1c6d391f6c44a0e5a800ab498ec50173491ff/pde_noise_explore.py#L33-L36). With diffusion removed, k changes from 0.06268 to 0.06258. The second component increases by B/10000. Both linearizations at (1,0) are stable. The separate nonzero-B equilibrium condition requires f ≥ 4(k+f)², false for both choices. This does not identify which run produced the image.
* [Chemotaxis, equations 3 and 14–20](https://doi.org/10.1007/s11538-023-01225-5) and [the archived matrix](https://github.com/mileknz/RD_chemotaxis/blob/f42990fb637aff545ce4479abe07225b78cc620b/Fig9_eigenvalues.m#L12-L14). In the large-packing limit take squared frequency 1, e = 1/20, v = 4/5, w = 25/2 and nominal sensitivity zero. The coordinates are perturbations about this state. Two entries omit e in the archived derivative. The differences are +41800y and −41800y. The corrected mode is stable and the archived mode grows. The supplied sensitivity interval is a separate robustness test. See LeanCAP/Chemotaxis.lean for the derivative and mode derivation. No inference about the full nonlinear PDE is intended.

## Benchmark provenance

The 23 other inputs use polynomial systems with distinct citation DOIs listed by [dysts](https://github.com/GilpinLab/dysts/tree/94fb593460b4ebc437c77e681fa06ed0b48b8fb2). See examples170/index.json for the model names, ordered states, parameters and DOIs. The source files are dysts/flows.py and dysts/data/chaotic_attractors.json. With that checkout at the pinned revision, run `python check_sources170.py /path/to/dysts`. It checks source expressions and metadata without importing the external project. These are secondary implementations associated with papers. Original articles and DOI mappings have not been independently adjudicated. Selection favors polynomial models with tractable rational equilibria. This collection cannot estimate an error rate in the literature.
