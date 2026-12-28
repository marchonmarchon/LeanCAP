# Two folds in a population model

Run from the repository root after installation.

    source .venv/bin/activate
    bash examples/outbreak/run.sh preview
    bash examples/outbreak/run.sh verify

The first run only searches. The second writes fresh certificates, exported Lean files and logs to a new results directory. Look for both **up verified** and **down verified**. The names refer to the higher and lower growth rates.

For positive population x, multiply the equilibrium equation
`r x (1 − x/10) − x²/(1+x²) = 0` by `10(1+x²)/x`. Both input files encode
`r(10−x)(1+x²) − 10x = 0` with different starting guesses. The extinction equilibrium is excluded.

| Input | Approximate x | Approximate r |
| --- | ---: | ---: |
| up.json | 1.1378052 | 0.5595250 |
| down.json | 4.7812838 | 0.3839707 |

To check the model independently, differentiate `r = 10x/((10−x)(1+x²))` on (0,10). The stationary points solve `x³−5x²+5 = 0`. Compare the exported equations with your intended model. These local fold proofs do not classify stability or rule out additional folds.
