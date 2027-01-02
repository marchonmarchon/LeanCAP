from fractions import Fraction as F
from pathlib import Path as P
import sys,json,hashlib,leandog
sys.path.insert(0,str(leandog.ROOT/'Core'))
import box_hint
def batch(rows):
    base=P(sys.argv[2]).read_bytes()
    base=base[:base.rindex(b'set_option maxRecDepth 16384')]
    assert hashlib.sha256(base.rstrip(b'\n')+b'\n').hexdigest()==leandog.ISOLATION_SPEC or hashlib.sha256(base[:-1]).hexdigest()==leandog.ISOLATION_SPEC
    with open('Unit.lean','wb') as f:
        f.write(base)
        for i,r in enumerate(rows):
            if r['form']=='divide-one':
                proof,br=box_hint.propose(r['raw'],'isolated')
                assert len(br)==1 and F(br[0][0])<=F(r['a'])<=F(br[0][1]),br
                f.write(f'\nnamespace Unit{i}\n{proof}\nend Unit{i}\n'.encode())
if __name__=='__main__':batch(json.load(open(sys.argv[1])))
