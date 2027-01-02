"""Regression checks for RC1 review contracts. No Lean runtime needed."""
from leandog.record import Snapshot
import leandog as ld
import sympy as s

def refused(f,*args):
    try:f(*args)
    except ValueError:return
    raise AssertionError('expected refusal')

def run():
    x,y=s.symbols('x y')
    raw=b'0 1 0 1 : x c 1 2 * ; y c -1 1 *'
    w=ld.sympy_worksheet([x/2,-y],[x,y],[0,0])
    def compare(w=w,label='growing',kind='continuous'):
        return ld.compare_model(w,raw,label,dynamics=kind)
    for kind in ('unknown','discrete'):
        assert compare(kind=kind)['comparison']=='blocked'
    assert compare(label='stable')['comparison']=='blocked'
    r=compare()
    assert r['comparison']=='structural match' and 'Supplied' in r['scope']
    assert not ld.acknowledge(r)['translation_verified']
    refused(ld.acknowledge,Snapshot(dict(r)))
    refused(compare,Snapshot(dict(w)))
    for a in ['x/2','0.5*x','x*0.5','(x+x)/4']:
        assert compare(ld.worksheet(('dx='+a+'\ndy=-y').encode(),'python',['x','y']))['comparison']=='structural match'
    for a in ['x-2*((x+0.000001)-0.000001)','x-2*((x+1)-1)','x+0*(1/x)']:
        w=ld.worksheet(('dx='+a).encode(),'python',['x'])
        result=ld.compare_model(w,b'R 1 0 1 : x 1 c -1 1 *','stable',dynamics='continuous')
        assert result['comparison']!='structural match'
    print('RC1 review controls passed')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    run()
