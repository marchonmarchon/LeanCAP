"""Independent oracles and Lean replay for 1.10."""
import json,traceback,sys
from pathlib import Path
from reconcile180 import certificate,replay


def case(k):
    return json.loads(Path('examples1100',k+'.json').read_text())


def controls():
    from fractions import Fraction as F
    from random import Random
    rng=Random(110)
    # Known inverse images on two-dimensional boxes. Both weights and coordinates vary.
    for i in range(1000):
        a,b=rng.sample(range(1,20),2)
        w=rng.randint(1,4)
        r=rng.randint(1,4)
        c=rng.randint(1,9)
        degree=1+i%4
        # Monotone on x>=0. With denominator 1+x the lower band still has its
        # unique threshold at r. y is independent and constrained to be >=2.
        den=[['1',0,0]]+([['1',1,0]] if i%3 else [])
        target=F(a*r**degree,1+r if i%3 else 1)
        inputs=dict(schema='leancap.nonlinear/1',source='known monotone threshold',
            depth=6,vary={'x':['0','0','4',str(w)],'y':['0','0','4',str(c)]},
            bands=[dict(lo=str(target),hi=str(a*4**degree),num=[[str(a),degree,0]],den=den),
                   dict(lo=str(2*b),hi=str(4*b),num=[[str(b),0,1]],den=[['1',0,0]])])
        src,o=certificate(inputs)
        assert list(map(F,o['candidate']))==[r,2] and F(o['upper'])==(r*w)**2+(2*c)**2
        assert F(o['lower'])<=F(o['upper']) and F(o['gap'])==F(o['upper'])-F(o['lower'])
    print('PASS 1000 two-parameter polynomial and rational controls',flush=True)
    for name,update in [
        ('empty',dict(equations=[[['1',1,0]],[['2',1,0]]])),
        ('quartic',dict(equations=[[['1',1,0]],[['1',0,-1]]])),
        ('focus',dict(field=[[['-1',0,1,0],['1',1,0,1]],[['1',1,0,0],['1',0,1,1]]])),
        ('focus',dict(branch=[[['1',0]],[['1',0]]])),
        ('shear',dict(frequency='0')),('space',dict(frequency='3')),
        ('shear',dict(curve=[[['1',0,0]],[['1',0,0]]]))]:
        try: certificate(dict(case(name),**update))
        except ValueError: pass
        else: raise AssertionError((name,update))
    print('PASS singular, degenerate, false branch, invalid orbit controls',flush=True)


def corrupt():
    for k,a,b in [
        ('quartic','system x}.encard = 2','system x}.encard = 3'),
        ('empty','system x}.encard = 0','system x}.encard = 1'),
        ('focus','HasDerivAt mu (1:ℝ)','HasDerivAt mu (2:ℝ)'),
        ('space','0<T ∧ T*(2:ℝ)','0<T ∧ T*(3:ℝ)')]:
        src=certificate(case(k))[0]
        assert a in src
        try: replay(src.replace(a,b))
        except ValueError as e:
            assert 'error' in str(e)
            print('PASS rejected mutation',k,flush=True)
        else: raise AssertionError(k)


def run():
    bad=[]
    for p in sorted(Path('examples1100').glob('*.json')):
        k=p.stem
        print('BEGIN',k,flush=True)
        try:
            src,r=certificate(case(k))
            print(r,flush=True)
            if 'real_equilibria' in r:
                assert r['real_equilibria']=={'coupled3':1,'quartic':2,'empty':0,'multiple':1}[k]
            if k in ('quadratic','focus'):
                assert r['critical']=='0' and r['crossing_rate']=='1'
                assert (r['frequency_squared'],r['quartic_focus'])=={
                    'focus':('2','-3/4'),'quadratic':('1','1/4')}[k]
            if k in ('invariant','space','shear'):
                assert r['period_pi']==('1' if k=='space' else '2')
            if '--lean' in sys.argv: print(replay(src)[-320:],flush=True)
        except Exception:
            traceback.print_exc()
            bad.append(k)
    if bad: raise ValueError(bad)
    controls()
    if '--lean' in sys.argv: corrupt()


if __name__=='__main__': run()
