# LeanDog Translator · untrusted review tool

This package has no Lean entry point, no verdict generator, and no dependency on Core. It is an extraction of restricted readers from the Apache-licensed LeanDog Beta 8 source, with a byte-preserving entry point and an early line-boundary rejection. Historical module names are retained. The internal helpers are not supported entry points.

In a separate Python 3.12 environment, install requirements.txt. Pass a file and the complete state names in their original order.

    python3 -m pip install -r requirements.txt
    python3 -E translate.py julia sample.jl x y > worksheet.json

The program returns 0 for a worksheet and 2 for a withheld proposal. A zero exit means only that extraction produced a review document. The CLI reads bytes directly and rejects lone carriage returns in all languages before any line splitting. Never normalize questionable files to force acceptance. Compare hashes with the original download. The reader cannot recover lost bytes.

Supported source labels are python, julia, matlab, r, latex, sbml and cellml, each with restricted coverage. R file versus string loading, dimensions, units, names, code execution, domain assumptions and scientific interpretation remain the reviewer's responsibility. Source is never run by the translator. Existing structural checks can share assumptions. Treat all worksheet fields including diagnostics as untrusted.

## Review procedure

1. Inspect original bytes, language, runtime version, comments, indices, state ordering, parameters, units, guards and output dimensions. Stop on disagreement.
2. Independently transcribe the equations and evaluation point from the primary material before comparing with the worksheet. Retain both records with author and date. Reconcile every discrepancy, including omitted assumptions.
3. Only if the question fits the restricted core grammar, prepare a separate explicit model file. The worksheet cannot be submitted to the core. No software check can attest that an independent person performed this review.
4. Cite only the mathematical conclusion about the explicit model. Retain the source interpretation as a separate review judgment. Existing Beta 8 studies are not upgraded.
