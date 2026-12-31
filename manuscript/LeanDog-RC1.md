# LeanDog 2.0: separating computational proposals from proof replay in dynamical systems

March Delfin · Release candidate methods draft

## Abstract

LeanDog combines numerical exploration, exact algebra, interval integration
and generated Lean proofs in a local research environment. Researchers can
select a mathematical claim, inspect the input and regenerate evidence from
a portable archive. We evaluate model transcription, numerical agreement,
formal replay and research workflow reliability separately. The current
benchmarks exercise selected finite-dimensional systems and controlled
examples. They provide no estimate of the prevalence of errors in published
research.

## Methods

The system reads restricted scalar equations without executing imported
programs. Coefficients are represented by rational strings. Numerical
exploration uses fixed-step Runge–Kutta integration and sampled Newton
searches. A separate Taylor engine encloses trajectories using outward
integer rounding and interval inclusion tests. Exact local Hopf analysis
uses symbolic derivatives and algebraic conditions. Those computations
depend on the Python implementation.

For supported claims a generator emits a Lean statement and proof. The
verification pipeline compiles the module, replays declarations and checks
axiom dependencies. The statement, including any unproved hypotheses, defines
the scope of the result. Review regenerates outputs from structured input.
Incoming proof files and historical logs are never run as verification code.
Agreement between a paper, the implemented model and the formal statement
still requires scientific judgment.

## Evaluation

The [model-level benchmark](../benchmarks/scienceBeta.csv) consists of the
23 archived systems in the 1.7 corpus. Complex-step differentiation and
SciPy eigenvalue calculations independently check 17 growth classifications
and six real-part enclosures. All 23 short-horizon DOP853 endpoints fell
inside the recorded Taylor boxes. The horizon was 1/64. The
[protocol](../BETA1.md) specifies offsets, tolerances and order. The skew
toward unstable examples motivates an additional 300 constructed spectra
equally divided among strictly stable, neutral and growing cases.

The Schnakenberg example provides a separate test of scope. The modal
determinant is 1 − 7k + 10k². The uniform equilibrium is spectrally
stable while the supplied mode k = 1/4 has a growing direction. The
certificate establishes properties of the modal matrices. It does not
show that a particular domain admits that eigenvalue or that nonlinear
patterns form.

## Limitations and reproducibility

Short-time agreement cannot establish long-time accuracy in chaotic
systems. The archived models are curated examples. The separate
[100-paper study](Study1110.md) concerns reported numerical settings.
Its denominator cannot be used as a count of formal model replications.
The software tests support reproducibility of the checked artifacts, while
independent human usability and external scientific review remain open.
For exact commands, artifact checks and the evaluation protocol see
[RC1](../RC1.md). The [earlier methods manuscript](LeanCAP.pdf) covers
the underlying continuation engine.
