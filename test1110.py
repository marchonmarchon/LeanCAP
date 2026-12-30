from pathlib import Path
import json,traceback,sys
from fractions import Fraction as Q
from reconcile180 import certificate,replay


def case(k):
    return json.loads(Path('examples1110',k+'.json').read_text())


def check():
    failures=[]
    for p in sorted(Path('examples1110').glob('*.json')):
        k=p.stem
        print('CASE',k,flush=True)
        try:
            d=case(k)
            src,r=certificate(d)
            print(r,flush=True)
            if k=='tube':assert r['conditional'] and r['max_multiplier']=='3/4'
            elif k=='balls':
                assert r['minimum']=='5' and r['multipliers']=={'0':'1','1':'2'}
            elif k in ('radial','shoot'):
                a,b=map(Q,r['interval'])
                f=lambda t:sum(Q(c)*t**i for i,c in enumerate(d['coefficients']))
                assert 0<a<=b and f(a)<=0<=f(b) and b-a<=Q(1,10**11)
            else:
                expected={'inconsistent':set(),'nearest':{(1,1),(-1,-1)},'singular':{(0,0)},
                          'tie':{(-1,1),(1,-1),(1,1),(-1,-1)}}[k]
                assert {tuple(map(Q,z)) for z in r['points']}==expected
                if k=='nearest': assert r['minimum']=='4' and len(r['minimizers'])==1
                if k=='tie':assert len(r['minimizers'])==4 and r['minimum']=='2'
            if '--lean' in sys.argv: print(replay(src)[-250:],flush=True)
        except Exception:
            failures.append(k)
            traceback.print_exc()
    if failures:raise ValueError(failures)
    for k,edit in [('tube',{'error':'1/5'}),('tube',{'jacobian':['0','1']}),('balls',{'witness':['2','0','1','0']}),('balls',{'witness':['0','0','0','0']}),('radial',{'frequency':'-1'}),('radial',{'decay':['0']}),
                   ('shoot',{'coefficients':['-1','2']}),('shoot',{'coefficients':['1','-1']}),
                   ('nearest',{'weights':['0','1']}),
                   ('tie',{'equations':[[['1',2,0],['-2',0,0]],[['1',0,1]]]})]:
        try:certificate(dict(case(k),**edit))
        except ValueError:pass
        else:raise AssertionError((k,edit))
    print('PASS domain, multiplier and elimination controls')
    if '--lean' in sys.argv:
        for k,u,v in [('radial','T*omega=2*Real.pi','T*omega=3*Real.pi'),
                      ('shoot','P s=s ∧','P s=s+1 ∧'),
                      ('singular','system x}.encard = 1','system x}.encard = 0'),
                      ('nearest','cost z1 ≤ cost x','cost z0 ≤ cost x')]:
            src=certificate(case(k))[0]
            assert u in src
            try:replay(src.replace(u,v))
            except ValueError as e:
                assert 'error' in str(e)
                print('PASS rejected mutation',k,flush=True)
            else:raise AssertionError(k)


if __name__=='__main__':check()
