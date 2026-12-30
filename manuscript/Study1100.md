# From reported parameters to verified dynamical claims

### A paired-source study of 105 research articles and two model audits with LeanCAP 1.10

March Delfin  
Research manuscript draft for methodological and subject-matter review

## Abstract

A numerical difference between an article and its software can reflect a change of dataset, an intentional override of a default, or a difference in the computation presented as the same example. We developed a static comparison procedure and applied it to a fixed public snapshot of *The R Journal*. Of 270 source bundles meeting file criteria, 105 yielded 343 comparable named numeric settings. Five differed. Review of the call sites attributed four flags to different contexts. The fifth changed a predictor column in a bootstrap forecast. The two reported first-step predictions differ by 1.714821. The effect on the final forecasts remains unresolved. In a separate analysis of two differential equation models, we used Lean to check local stability and parameter reconciliation for reduced systems. One field discrepancy preserved local stability. The other reversed the local classification and could not be repaired by changing the tested sensitivity alone. These results motivate reporting the source match, mathematical effect and scientific conclusion separately.

## 1. Question and design

How much evidence is required to move from two different literals to a scientifically consequential discrepancy? We separate three questions.

1. Do the sources specify the same numerical value for the same named argument?
2. Do the two sites concern the same calculation?
3. Does a quantity of scientific interest change under otherwise identical conditions?

The first study addresses question one and reviews the flagged sites for question two. The two purposively selected dynamical examples illustrate a narrow answer to question three using the local spectrum of a fixed equilibrium. They are separate from the journal sample. The study was exploratory. No protocol was preregistered. The file selection and extraction rules were developed after inspecting examples. They require prospective validation.

## 2. Methods

### 2.1 Source selection

We used the journal's [deployment tree](https://github.com/rjournal/rjournal.github.io/tree/ebcdfa5ed820b6303fea1d59ea669fcd53613aba/articles). The unit was an article identifier. We screened article directories with IDs from 2017 through 2026 containing at least one top-level TeX file after excluding wrappers and preambles, and exactly one top-level ZIP. We selected the first TeX filename in lexical order, ranking names with the RJ- prefix last. This convention can select the wrong source when a directory contains multiple manuscripts. The resulting sample contained article IDs from 2021 through 2026.

The extraction program read archives of at most 20 MB in memory. It considered R scripts up to 600,000 bytes, excluded macOS metadata and README scripts, preferred a script with the selected article's stem, then selected by descending size and lexical name. It never executed the archived R programs. The [paired records](../study1100/pairs.json) identify the files, member paths, hashes and line locations. The [unmatched list](../study1100/unmatched.txt) preserves article IDs without usable pairs.

### 2.2 Extraction and independent checks

The parser recognized single-line named numeric arguments in function calls. It removed ordinary comments and quoted strings heuristically, tracked nested parentheses and ignored a list of presentation and utility functions. Each function–argument pair had to occur exactly once among extracted values on each side. Decimal and scientific notation were converted to exact rational values. No empirical tolerance was applied. The reader did not resolve positional arguments, symbols, defaults, units or call dispatch. Some utility calls remain in the sample.

A separately written reader on a second hosted environment re-downloaded the article sources and companion archives, checked the article, archive and script digests, and re-read both literals at each recorded location. This targeted check tests the recorded observations. It cannot estimate false negatives. A secondary text check compared the suffix after the function's opening parenthesis through the line ending after whitespace and trailing semicolon removal. It required a closing parenthesis, equal values and no ellipsis. This is stricter than matching numeric values but still cannot establish equal evaluation environments. Both readers were developed in the same project.

### 2.3 Dynamical model comparison

For the two examples we supplied explicit normalized equations, parameters and an equilibrium. The preparation fixes the state ordering, reductions and units. The batch reader records file and line provenance and translates the expressions to rational polynomials. For fields $F$ and $G$ we compare their values as polynomials in the state variables. For each adjustable code parameter vector $p$, expanding $G(x,p)-F(x)$ yields coefficients $c_j(p)$. Exact field agreement requires every coefficient to vanish. The minimum correction minimizes $\sum_i w_i^2(p_i-p_i^0)^2$ subject to those conditions and the stated bounds. The examples use unit weights and affine constraints.

Lean checks generated mathematical statements about these specific normalized fields. The proof checker does not confirm extraction fidelity, the appropriateness of the reduction, the meaning of a parameter or the interpretation of a figure. We assess local materiality by a change in spectral classification at the selected equilibrium. A matching classification is insufficient evidence of identical nonlinear dynamics.

## 3. Results

### 3.1 Paired-source screen

| ID year | Screened | Comparable |
|---|---:|---:|
| 2021 | 50 | 23 |
| 2022 | 55 | 27 |
| 2023 | 68 | 21 |
| 2024 | 33 | 11 |
| 2025 | 28 | 11 |
| 2026 | 36 | 12 |
| Total | 270 | 105 |

Of 343 comparisons, 338 had equal numeric values. In 82 articles, a total of 217 comparisons also passed the suffix check. The 165 bundles without a comparable setting remain unclassified. The [comparison ledger](../study1100/comparisons.csv) records every included value. Numeric matches were not individually adjudicated for semantic equivalence.

### 3.2 Review of mismatches

| Source | Argument | Article | Script | Interpretation |
|---|---|---:|---:|---|
| [drclust](https://doi.org/10.32614/RJ-2025-046) | redkm K | 5 | 3 | Macro data versus simulated data |
| drclust | redkm Q | 3 | 2 | Same change of context |
| [FuzzySimRes](https://doi.org/10.32614/RJ-2024-016) | AntitheticBootstrap cutsNumber | 1 | 3 | Signature versus example |
| FuzzySimRes | EpistemicCorrectedVariance cutsNumber | 1 | 100 | Signature versus example |
| [starvars](https://doi.org/10.32614/RJ-2022-018) | predict st.num | 5 | 3 | Different column in analogous forecast calls |

In drclust, article line 628 and script line 337 operate on different input objects. The R script also contains positional calls, highlighting the limits of named-argument matching. In FuzzySimRes, article lines 356 and 419 describe interfaces. Script lines 49 and 61 supply explicit settings. The article also presents a variance example using 100 cuts at line 425.

In starvars, both sites assign a bootstrap prediction for the same named fit and horizon. The article selects column 5 and the supplement selects column 3 (TeX line 462, starvars.R line 53). The column selects a dependent variable for updating the transition variable under the conditions in the article. A change can affect a later prediction if that update is active and the selected columns differ. At the displayed precision, the first-step forecasts are 3.508982 for column 3 and 1.794161 for column 5, an absolute difference of 1.714821. In [starvars 1.1.11](https://github.com/cran/starvars/blob/49525dfc591c72162cac2cbc59abf30d05608450/R/predict.VLSTAR.R#L69-L170), line 77 selects this input when no future transition series is supplied. Line 158 uses it in a logistic gate during the second bootstrap step. With the fitted parameters and bootstrap draws fixed, an output coordinate of the form $a+b/(1+\exp(-\gamma(u-c)))$ must change for distinct inputs if $b$ and $\gamma$ are nonzero. LeanCAP.Dynamics.gateEffect proves this implication. The displayed decimal subtraction is checked separately. This is a conditional mechanism. The archived analysis may have used another version. We did not establish a nonzero effective coefficient or measure the forecast difference. A controlled replication would hold the fitted object, package versions, data and random number stream fixed and change just this index. The [literal alignment problem](../study1100/forecast.json) selects 5 to match the text. This comparison gives no preference to either specification as a scientific choice.

### 3.3 Local materiality in two dynamical systems

For [Gray–Scott](https://doi.org/10.1371/journal.pcbi.1011589), comparing the reported setting with the [archived code](https://github.com/AlexDR1998/NCA/blob/d8d1c6d391f6c44a0e5a800ab498ec50173491ff/pde_noise_explore.py#L33-L36) gives $k=0.06268$ and $0.06258$, respectively. The second uniform kinetic equation differs by $0.00010B$ (code minus article). At $(1,0)$ the linearized eigenvalues are $-f$ and $-(f+k)$, both negative at both settings. Varying only the code's $k$ in $[0.060,0.065]$ gives the unique exact field match at $0.06268$. Neither the homogeneous calculation nor this parameter alignment establishes spatial pattern equivalence.

For the [chemotaxis model](https://doi.org/10.1007/s11538-023-01225-5) and [archived matrix](https://github.com/mileknz/RD_chemotaxis/blob/f42990fb637aff545ce4479abe07225b78cc620b/Fig9_eigenvalues.m#L12-L14), use the large-packing reduction and squared frequency one. At zero nominal sensitivity the second and third components differ by $41800y$ and $-41800y$. The article-derived mode is stable and the code-derived mode has growth. The sensitivity changes the first equation only. Varying it in $[0,0.0001]$ cannot cancel either residual. This conclusion concerns the specified mode and reduction, with no claim about the full PDE.

## 4. Computational checks

We generated 1,000 distinct monic polynomials with seed 1100, 200 per degree from two through six, with integer coefficients sampled uniformly from −15 through 15. All three methods received the square-free part. We compared the LeanCAP Bernstein partitioner with SymPy 1.14.0 real-root counting and mpmath 1.3.0 polynomial roots at default precision. The numerical count used an absolute imaginary-part cutoff of $10^{-9}$ and a maximum of 100 iterations. The methods share input preparation. SymPy supplies polynomial arithmetic for the proposer. The independent count uses a different algorithm.

| Method | Returned | Disagreements with SymPy | Median time per input (ms) |
|---|---:|---:|---:|
| LeanCAP partition search | 1,000 | 0 | 24.888 |
| SymPy count_roots | 1,000 | Reference | 0.415 |
| mpmath polyroots | 1,000 | 0 | 3.147 |

These are sequential, single-run wall times on one [Ubuntu 24.04 hosted job](https://github.com/marchonmarchon/LeanCAP/actions/runs/52702157292/job/163103916393) with Python 3.12. They include method-specific conversion and exclude common preprocessing, multivariate elimination, Lean generation and proof checking. LeanCAP's median was approximately 60 times SymPy's. The methods return different information. The partition search constructs sign and monotonicity regions for later certification. These data show no speed advantage or accuracy advantage on this set. Highly clustered and repeated roots need separate stress testing. The benchmark does not compare continuation packages or measure full certification latency.

For optimization, a second family of 1,000 controls varied the degree, denominator, threshold and objective weights over a two-dimensional box. The first constraint is monotone in the first coordinate, and the second imposes a lower bound of two on the other. The nearest feasible point follows directly from these thresholds. The controls test the proposal engine. Only the selected examples undergo formal replay. Inputs with false solution counts, false crossing rates and false period equations test rejection.

## 5. Interpretation and limits

The observed five flags are a screen yield. They cannot be used to estimate error prevalence. The journal, availability of source bundles, single-script rule, parser grammar and repeated use of related examples all induce selection or dependence. Contextual review rejected four flags. We did not reproduce the forecast or test author intent. The two dynamical cases were selected because discrepancies were already known. They supply no prospective estimate of sensitivity.

The strongest defensible claim is conditional. Once the equations, interpretation and parameter domain are fixed, the checker can distinguish equality, bounded corrective changes and some exclusions. The study gives evidence for targeted source inspection and separate formal follow-up. A future confirmatory study should prespecify selection, mask the second reviewer to algorithmic flags, sample unflagged sites, and reproduce numerical outputs under pinned environments.

## Reproducibility and attribution

The [release guide](../MATH1100.md) gives commands and data formats. Each article is identified by DOI in the ledger. Its original authors retain credit for the publication and companion code. The repository distributes extracted facts and locations. Hosted cross-checks constitute an automated rerun. Independent external investigators have not reviewed the study or replicated its scientific findings.
