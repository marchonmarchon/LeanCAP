from pathlib import Path
import json
from reconcile180 import certificate,replay

for k,old,new in [
    ('forced','Function.Periodic y 1','¬ Function.Periodic y 1'),
]:
    d=json.loads(Path('examples202',k+'.json').read_text())
    src,r=certificate(d)
    print('BEGIN',k,r,flush=True)
    print(replay(src)[-350:],flush=True)
    assert old in src
    try:
        replay(src.replace(old,new,1))
    except ValueError as e:
        assert 'error' in str(e)
        print('REJECTED',k,flush=True)
    else:
        raise AssertionError(k)
