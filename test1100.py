"""Independent oracles and Lean replay for 1.10."""
import json,traceback,sys
from pathlib import Path
from reconcile180 import certificate,replay


def case(k):
    return json.loads(Path('examples1100',k+'.json').read_text())


def run():
    bad=[]
    for p in sorted(Path('examples1100').glob('*.json')):
        k=p.stem
        print('BEGIN',k,flush=True)
        try:
            src,r=certificate(case(k))
            print(r,flush=True)
            if 'real_equilibria' in r:
                assert r['real_equilibria']=={'quartic':2,'empty':0,'multiple':1}[k]
            if '--lean' in sys.argv: print(replay(src)[-320:],flush=True)
        except Exception:
            traceback.print_exc()
            bad.append(k)
    if bad: raise ValueError(bad)


if __name__=='__main__': run()
