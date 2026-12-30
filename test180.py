"""Independent rational checks, rejection controls, and Lean mutation tests."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import tempfile
from reconcile180 import certificate, reconcile, replay

def load(key):
    return json.loads(Path('examples180',key+'.json').read_text())

def run():
    expected={
        'gray-exact':(['3129/50000'],True),
        'gray-band':(['6259/100000'],False),
        'gray-quiet':(['1567/25000'],False),
        'gray-excluded':None,
        'chem-original':None,
        'chem-quiet':(['5681/110000'],False),
        'chem-repair':(['1/20'],True),
        'weighted':(['4/5','1/5'],False),
        'three':(['1/3']*3,False)}
    assert set(expected)=={x.stem for x in Path('examples180').glob('*.json')}
    sources={}
    for key,want in expected.items():
        case=load(key)
        src,r=certificate(case)
        sources[key]=src
        if want is None:
            assert r['outcome']=='impossible' and 'theorem impossible' in src
        else:
            assert (r['nearest'],r['identifiable'])==want
            assert F(r['cost'])==sum((F(w)*(F(a)-F(p)))**2 for a,(p,l,u,w) in zip(r['nearest'],case['vary'].values()))
            assert all(F(l)<=F(a)<=F(u) for a,(p,l,u,w) in zip(r['nearest'],case['vary'].values()))
            assert 'theorem minimal' in src
            assert bool(r['robust_box'])==(key in ('three','gray-quiet','gray-band','chem-quiet'))
        print('PASS',key,r['outcome'],r.get('nearest'),flush=True)
    f=F('0.06230')
    for i in range(5001):
        k=F('0.060000')+F(i,1000000)
        assert -f<0 and -(k+f)<0
        assert (abs((k+f)-(F('0.06258')+f))<=F('0.00001'))==(F('0.06257')<=k<=F('0.06259'))
    for i in range(11001):
        m=F(i,11000)
        a=2200*(-1+2*F(4,5)*F(25,2)*m)-1
        b=2200*F(4,5)**2*F(1,20)
        c=-4400*F(4,5)*F(25,2)*m
        d=-1-b
        assert (a+d<=0 and a*d-b*c>=0)==(m<=F(5681,110000))
        assert (a==-1 and c==-2200)==(m==F(1,20))
    for bad in ['a*b','a**2','a/0','a/b','z','a()','0.1e3']:
        t=load('weighted')
        t['target']['bands'][0][1]=bad
        try: certificate(t)
        except ValueError: pass
        else: raise AssertionError(bad)
    for bad in [['0','1','0','1'],['0','0','1','0'],['0','0','1','-1']]:
        t=load('weighted')
        t['vary']['a']=bad
        try: certificate(t)
        except ValueError: pass
        else: raise AssertionError(bad)
    with tempfile.TemporaryDirectory() as tmp:
        dest=Path(tmp)/'evidence'
        assert reconcile(Path('examples180/weighted.json'),dest,True)['status']=='unverified'
        try: reconcile(Path('examples180/weighted.json'),dest,True)
        except ValueError: pass
        else: raise AssertionError('overwriting existing evidence')
    print('PASS 16002 rational evaluations and rejection controls',flush=True)
    if '--lean' not in sys.argv: return
    for key,src in sources.items():
        print('Verifying',key,flush=True)
        print(replay(src)[-250:],flush=True)
    for key,old,new in [
        ('gray-exact','theorem feasible : fits (3129/50000:ℝ)','theorem feasible : fits (1:ℝ)'),
        ('gray-band','p0 ≤ (6259/100000:ℝ)','p0 ≤ (1:ℝ)'),
        ('weighted','theorem minimal (p0 p1 : ℝ) (h : fits p0 p1) : cost (4/5:ℝ)','theorem minimal (p0 p1 : ℝ) (h : fits p0 p1) : cost (3:ℝ)'),
        ('chem-repair','p0 = (1/20:ℝ)','p0 = (1:ℝ)'),
        ('gray-excluded','(-313/5000:ℝ)','(-3/50:ℝ)')]:
        src=sources[key]
        assert old in src,(key,old)
        try: replay(src.replace(old,new))
        except ValueError as err:
            assert 'error' in str(err),err
            print('PASS rejected mutation',key,flush=True)
        else: raise AssertionError(key)
if __name__=='__main__': run()
