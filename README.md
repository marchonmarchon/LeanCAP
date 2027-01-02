# LeanDog 3.0 RC1

Release candidate for testing. Install alongside older versions in a fresh directory and virtual environment. Preserve original studies and receipts with their old version for reproduction. The RC1 reader deliberately refuses legacy studies. Do not relabel a historical result.

## RC1 source review
## Audit 31 corrections

Every command option can appear once. A repeated flag is an error even if its values are identical. Omit --target when deliberately reviewing without an independent target. Explicit target and context files require JSON objects. A target needs a nonempty locator, an ordered list of state names, matching exact coordinate strings and a parameter object. A malformed request exits with a nonzero status and no result. Valid reviews can report blocked or mismatch with exit status zero. Check the comparison field before accepting a match. Only a separate Core verification can issue a mathematical certificate.

For a one-element state vector, both x, = u and (x,) = u are supported. Run python test_rc1.py to replay the permanent regressions.

## Independent Python grammar

The second reader scans ASCII source directly, checks indentation and brackets and builds expressions with a precedence parser. It consumes the original bytes without using ast, tokenize or the first reader's rendered expressions. Profiled functions compare the selected name, argument names, defaults, assignments, subscripts, operations and returned coordinates before numerical substitution. The two paths also compare the final exact trees. Legacy Python association requires independent tree agreement. Numeric exports require a second read of all entries. Tabs, explicit backslash continuations, semicolon statements and general Python can be withheld. Run test20.py for injected disagreement tests.

Choose a top-level function or a plain single-method class using the function key, for example "Sim._rhs". Restricted modules may contain several such definitions. Only a literal from dysts.base import staticjit declaration is recognized for static import evidence. Runtime import resolution, dispatch and caller overrides remain unverified.

Use --parameters params.json with --context bindings.json on worksheet or review, or choose the optional Studio parameter file. In Python call ld.bind_parameters(context, raw_bytes). Use a UTF-8 JSON object with unique parameter names. The exact bytes are included in the review snapshot and hashed. Reload after any disk change. A snapshot cannot monitor external edits. Avoid private data in this file.

Optional point uses exact canonical strings in slot order. A matrix declared as a linearization requires an operating point. Optional units have the form {"time":"s","states":{"x":"m","y":"m"}}. When supplying an independent field target, repeat the units and parameter_sha256 if present, and preserve the locator. These checks compare metadata only. A unit conversion, a physical dimension check and a derivation of the linearized matrix remain the researcher's responsibility.

Use **Inspect layout** before **Prepare worksheet**. Source recognition identifies a possible layout, without checking that it is valid. Confirm the state order, time convention and parameter origin separately. Any changed input requires a fresh worksheet. CLI inspection reads original bytes without importing user code.

    python -m leandog inspect python field.py
    python -m leandog worksheet python field.py x y --context bindings.json
    python -m leandog review model.ld stable --dynamics continuous python field.py x y --context bindings.json

For the Python API use the same JSON object as the context keyword. In Studio choose the convention from the menu and omit profile from the bindings box. Supplying a profile replaces the original Python reader with a restricted static reader.

| Profile | Supported layout | Example bindings file |
|---|---|---|
| time-first | f(t, vector, ...) with constant indexing or ordered unpacking | {"profile":"time-first"} |
| state-first | f(vector, t, ...) | {"profile":"state-first","parameters":{"gain":"1/2"}} |
| dysts | Isolated _rhs method with named coordinates, then t, then sorted parameters | {"profile":"dysts","decorator":"staticjit","parameters":{"a":"1.4","b":4}} |
| matrix | Explicit numeric A assignment, optionally B, C, D with matching dimensions | {"profile":"matrix","role":"open-loop","timebase":"continuous"} |

For dysts, explicitly provide every parameter even when the method has defaults. The calling class may override them. Vector callbacks retain their labeled defaults unless overridden.

Example embedded in a notebook or Python session

```python
import leandog as ld
source = b"def f(t,u,k=2):\n a=-u[0]\n b=-k*u[1]\n return a,b"
sheet = ld.worksheet(source, "python", ["x","y"], context={"profile":"time-first"})
raw = b"0 1 0 1 : x c -1 1 * ; y c -2 1 *"
review = ld.compare_model(sheet, raw, "stable", dynamics="continuous")
print(review["comparison"], review["blocks"])
```

The new profiles handle 1–10 ordered states. Use plain decimal numeric constants, exact parameter strings or integers. A parameter list must use constant indices. A declared value overrides the corresponding signature default. Local scalar names may be assigned once. The final list or tuple determines output order. Unused expressions, branches, arbitrary calls, mutation and ambiguous bindings are withheld. Diagnostics include original lines and parameter origins. The reverse reader walks every returned coordinate back to the original state or parameter. Both readers use Python syntax and share the declared context. They cannot disprove an incorrect user declaration.

A decorated excerpt is reviewed only as a mathematical body. Confirm staticmethod or staticjit explicitly. The reader does not authenticate decorator imports, class inheritance, JIT behavior or a parameter file. Supply an isolated function or an unambiguous single-method class. Preserve the containing file separately and identify it using the optional locator. Do not remove a decorator or reorder an expression merely to obtain a match.

For numeric exports use A = [[-1,0],[0,-2]] or a literal list wrapped by np.array, array or Matrix. The matching scope is the numeric A array. Roles are open-loop, closed-loop and linearization. The supplied matrix already needs to incorporate any controller or linearization. Values in B, C and D are checked for layout only. State order and timebase are supplied declarations. No feedback calculation, converter, descriptor model, delay or discrete proof is included. MATLAB A assignments get dependency diagnostics only. Inspect missing parameters before entering an independent numeric export. A locator or declaration cannot establish the MATLAB source.

Run python verifyrc.py, python test_integrity.py, python test18.py and python test19.py in app with assertions enabled.

## Before comparing any source

Select the original dynamics explicitly. Unknown and discrete models stay detached from continuous-time ODE claims. The default for existing API calls is unknown. A source match is a transcription aid. The review only checks the declared exact interpretation. Check language conventions, time direction, parameter values, units and ordered slots yourself. If you rewrite a model, preserve both versions and label the transcription.

Julia review requires julia on PATH and R review requires Rscript. They are external, including on Windows. The readers parse the complete source without executing it and compare ordered scalar trees. Only a narrow arithmetic subset is eligible. Prefer indexed outputs in order, integer literals and explicit products. Julia uses du and u, R uses list(c(...)) with state indexing. Python uses the Python AST and checks compilation. In the original wrapped Python reader supply time first, then the state vector. Multiple statements, aliases and general code can be withheld. MATLAB, SBML and CellML remain worksheet-only. A missing native reader blocks association. Do not bypass a refusal by renaming the language.

RC1 screens large constants, constant folding, offset cancellation and signs at finitely many binary64 perturbations. These checks can miss discrepancies or reject benign inputs. They do not model the actual runtime. Prior simplification of a SymPy object can permanently erase holes. An exact Jacobian and Hurwitz precheck can veto a label but cannot issue a certificate. Core checks still take only the .ld bytes and a requested claim.

For a research target, enter an independent record in Studio or pass target= to compare_model or --target path.json to the review command before the language. For example

    {"locator":"Equation 3, origin","states":["x","y"],"point":["0","0"],"parameters":{}}

Use ordered coordinates and reduced rational strings. The record must agree with the literal and parsed parameters. It is user-supplied context. The optional locator cannot establish paper provenance. Without a record, a point chosen only in the literal is marked as such. Recapture original input after edits. Imported JSON and reconstructed snapshots have no standing for review.

## Studio

Use Python 3.12 with pip install -r requirements.txt followed by python launch3.py. The Windows archive includes Python and the worksheet dependencies. Extract the entire folder before using Start LeanDog.cmd. Stop the server with Ctrl+C. Use trusted local files and a trusted machine.

For proofs install elan and Git and follow Core/README.md from app/Core first. Lean 4.28.0 and the pinned mathlib build are external dependencies on every platform. They require an initial download or a prepared environment. To pass the project environment to Studio, run lake env python ../launch3.py from Core. Without this toolchain you can review worksheets but cannot verify models.

## Migrate one model

1. Identify the exact matrix, expression or state equations, signs, parameter values, units, time direction, equilibrium and variable order independently. A Translator worksheet can help locate these. Review assumptions and omitted branches against the original scientific model. A second reader should compare the transcription against the original independently.
2. Enter an explicit .ld model as specified in Core/README.md. Unsupported constructs and unknown data require stopping. A dimension reduction is a separate mathematical claim. Never truncate a larger system to fit.
3. Select the matching claim and request verification. Compare the final literal or rendered MODEL line with the reviewed input and replay the downloaded Certificate.lean with lake env lean. Preserve the literal, proof, compiler log and receipt together. Treat failures as unknown.
4. Report only the exact model, domain and verified statement. No source agreement, nonlinear behavior, boundedness, experimental validity or paper discrepancy follows automatically.

## Python

Install the wheel into an isolated environment with pip. For notebooks also install ipykernel and use that environment as the kernel. Launch Jupyter under lake env from the prepared Core directory. See LeanDog-Start.ipynb. From the same Core directory with the wheel installed try

    lake env python -m leandog verify examples/complete.ld stable fresh-proof
    python -m leandog worksheet julia ../Translator/sample.jl x y

The historical analyze and certify_stability adapters stop explicitly. Other old adapters and batch paths are absent. sympy_worksheet describes already constructed expressions. SymPy may have lost domain constraints during simplification. No automatic conversion or inheritance of a label is supported.

## Admission

admission.json records the inventory and deferred obligations. Only the pinned Core theorems for an explicit planar polynomial or a continuous-time rational matrix of order one through three or triangular form of any positive finite order, plus all three spectral claims for rational orders four through ten and literal polynomial linearization for orders three through ten, together with the three Beta 16 routes below, are admitted. Historical schema names and Lean files identify material for review. They do not count distinct theorems. No historical route has permission to certify. To reproduce the smoke checks run python verifyrc.py. To build a wheel install setuptools and wheel and run python build.py dist.

The optional CI template assumes app is the repository root.

legacy-index.json keys the withheld Beta 8 Python and Lean files by path and SHA-256. Declaration hints come from top-level Python syntax and a Lean text scan. Each file is withheld in full, including any unnamed or missed declarations. Reusing a helper in a worksheet confers no mathematical authority.

## Existing rational and interval routes

The existing verify command and Studio accept these three kinds of proof request. Each example file lives under Core/examples. Run from the prepared Core folder with a fresh output directory.

    lake env python -m leandog verify examples/rational.ld stable rational-proof
    lake env python -m leandog verify examples/interval.ld enclosed interval-proof
    lake env python -m leandog verify examples/roots.ld isolated roots-proof
    lake env lean -s65536 roots-proof/Certificate.lean

The first checks a rational system at (1,0), the second bounds x/y + 1/3, and the third isolates both zeros of x² − 2 on [−2,2]. See Core/README.md for the grammar and proof limits. Enter the original divisions before symbolic simplification. A lost restriction cannot be reconstructed from the simplified expression. Verification covers the submitted literal only.

## RC1 input integrity

The mathematical admission list is frozen. Public proof requests now run Lean twice. The parent regenerates the proof suffix with the installed template code, checks the pinned prefix, compares the full receipt to typed evidence and replays the approved proof. Use a fresh evidence directory. To recheck a historical proof, independently confirm the literal and label, then use verify again. Keep the original evidence separate.

The worksheet format is leandog.untrusted-proposal/2. Capture a new worksheet for each edit. Preserve exact source bytes. A copied JSON dictionary is historical data. Use a fresh in-memory snapshot for review and IPython display. Never infer an empty domain from an empty list of known restrictions.

In the app directory, compare a literal to a source with

    python -m leandog review Core/examples/complete.ld stable --dynamics continuous julia Translator/sample.jl x y

In Studio, prepare a worksheet, open the Core view, enter a literal and choose Review literal and compare worksheet. Inspect each derivative, the original equation, units, state order, point, parameters and domain. You may acknowledge a match separately. Editing an input clears the current proof and review. The downloadable certificate covers the literal only. The review is session-local.

For Python and Jupyter use ld.compare_model(sheet, literal_bytes, label, dynamics='continuous'). ld.acknowledge(comparison) records an unverified acknowledgment only for a matching snapshot. Rerun worksheet preparation after changes. A saved notebook can retain historical outputs. Never use a saved output as a current verdict.

- SymPy accepts ordered lists or tuples for equations, states and coordinates. Provide exact rationals. Use a dictionary or duplicate-free pairs for parameters only. Supply expressions polynomial before substitution. Symbols declared with unsupported assumptions are refused. The snapshot covers already constructed objects. Simplified denominators, overwritten keys and the provenance of a rational can be lost before the call.
- Planar x,y comparisons use bounded exact polynomial coefficients when no source guards are lost. P and R also compare bounded exact polynomial coefficients. Variable divisors require identical R trees. Algebraically equivalent rewrites can produce a mismatch. A source with no point leaves point selection entirely to the literal. A structural match is an aid to review and cannot prove correspondence.
- M and I have independent previews. Association with a source field is blocked. Interval enclosure can overestimate range. The polynomial fallback allows division by a literal one and rationally split quadratics. Failed isolation gives no root count. Only a verified empty list establishes zero roots on the supplied interval.
- Use explicit derivative notation, single-letter variables, explicit products and grouped exponents in TeX. Use plain decimal literals in source programs, and exact numerator denominator pairs in .ld files. Retain original line endings. Non-ASCII programs and unsupported wrappers require manual transcription.
- SBML Level 3 versions 1 and 2 and CellML 2.0 have limited namespace-aware snapshot readers. All XML associations remain blocked pending native format and unit validation. Preserve initialization separately. For MATLAB use a literal column when orientation matters. Indexed writes alone cannot establish a column.

Run python verifyrc.py and python test_integrity.py with assertions enabled to check the admission inventory and Audit 24 controls. The tests require SymPy. Full proof checks require the prepared Lean environment.
