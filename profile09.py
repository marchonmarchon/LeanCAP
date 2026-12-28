"""Repeatable numerical benchmarks. The two phases are independently timed."""
from generate_full import generate
from full_bratu import check
from time import perf_counter
from statistics import median
from contextlib import redirect_stdout
from io import StringIO
import platform,json
from pathlib import Path
print(platform.machine(),platform.python_version(),platform.platform())
for n in (8,16,32):
    m=2*n+1
    start=perf_counter()
    c=generate(n)
    elapsed=perf_counter()-start
    if n>8 and c!=json.loads(Path('full16.json' if n==16 else 'B32.json').read_text()):
        raise ValueError('regeneration failed')
    times=[]
    for _ in range(5):
        with redirect_stdout(StringIO()):
            start=perf_counter()
            check(c,n)
            times.append(perf_counter()-start)
    size=len(json.dumps(c,separators=(',',':')).encode())+1
    print(f'n={n} dim={m} search_s={elapsed:.4f} check_median_s={median(times):.6f} witness_bytes={size}',flush=True)
