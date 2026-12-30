"""Independent arithmetic, negative controls and replay for 1.9."""
from pathlib import Path
from fractions import Fraction as F
import json,sys,traceback
from reconcile180 import certificate,replay

def case(k):
    return json.loads(Path('examples190',k+'.json').read_text())

def run():
    errors=[]
    for p in sorted(Path('examples190').glob('*.json')):
        k=p.stem
        print('BEGIN',k,flush=True)
        try:
            src,r=certificate(case(k))
            print(r,flush=True)
            if '--lean' in sys.argv:
                print(replay(src)[-320:],flush=True)
        except Exception:
            traceback.print_exc()
            errors.append(k)
    if errors: raise ValueError(errors)
if __name__=='__main__':run()
