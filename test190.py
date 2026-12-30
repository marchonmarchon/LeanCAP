"""Independent arithmetic, negative controls and replay for 1.9."""
from pathlib import Path
from fractions import Fraction as F
import json,sys,traceback
from reconcile180 import certificate,replay

def case(k):
    return json.loads(Path('examples190',k+'.json').read_text())

def random_controls():
    from nonlinear190 import certificate as nonlinear
    from random import Random
    rng=Random(190)
    for i in range(1000):
        # Independently soluble shells defined by a translated squared distance.
        c=F(rng.randint(-5,5),3)
        step=F(rng.randint(1,6),4)
        a=F(rng.randint(1,7),3)
        w=F(rng.randint(1,4))
        radius=step*rng.randint(1,5)
        target=a*radius**2
        ceiling=a*(radius+step)**2
        s={'schema':'leancap.nonlinear/1','source':'generated control',
           'depth':3,'vary':{'x':list(map(str,[c,c-4*step,c+4*step,w]))},
           'bands':[{'lo':str(target),'hi':str(ceiling),'den':[['1',0]],
                     'num':[[str(a),2],[str(-2*a*c),1],[str(a*c*c),0]]}]}
        src,r=nonlinear(s)
        if radius>4*step:
            assert r['outcome']=='impossible' and ' : False' in src
        else:
            z=F(r['candidate'][0])
            assert abs(z-c)==radius and F(r['upper'])==(w*radius)**2
            assert F(r['lower'])<=F(r['upper']) and F(r['gap'])==F(r['upper'])-F(r['lower'])
            assert r['identifiability']=='multiple'
            if 'robust_box' in r:
                l,h=map(F,r['robust_box'][0])
                assert l<h and not l<c<h and radius<=min(abs(l-c),abs(h-c))
                assert max(abs(l-c),abs(h-c))<=radius+step
    print('PASS 1000 translated quadratic shells',flush=True)


def adversarial():
    from nonlinear190 import certificate as nonlinear
    for key,change in [
        ('islands',lambda d:d.update(depth=11)),
        ('ratio',lambda d:d['bands'][0].update(den=[['1',1]])),
        ('ratio',lambda d:d['bands'][0].update(den=[['-1',0]])),
        ('ratio',lambda d:d['bands'][0].update(num=[['1',5]])),
        ('islands',lambda d:d['vary']['x'].__setitem__(3,'0')),
        ('islands',lambda d:d['bands'][0].update(lo='2',hi='2')),
        ('radical',lambda d:d.update(radicand='-1')),
        ('radical',lambda d:d.update(digits=True))]:
        d=case(key)
        change(d)
        try: nonlinear(d)
        except ValueError: pass
        else: raise AssertionError((key,d))
    for k,delta in [('cubic',{'coefficients':['0','0','1']}),
                    ('cubic',{'rounds':True}),('cubic',{'interval':['1','2']}),
                    ('chain',{'scalar':['-2','0','1']}),
                    ('mixed',{'matrix':[['0','2'],['1','0']]}),
                    ('hopf',{'frequency':'0'}),('pitchfork',{'gain':'-1'}),
                    ('transcritical',{'rate':'0'})]:
        try: certificate(dict(case(k),**delta))
        except ValueError: pass
        else: raise AssertionError(k)
    print('PASS domain, denominator, syntax and inconclusive controls',flush=True)


def inspect_result(k,r):
    if k in ('islands','coupled'):
        assert r['gap']=='0' and F(r['upper'])=={'islands':1,'coupled':F(1,2)}[k]
    if k=='excluded': assert r['outcome']=='impossible'
    if k=='ratio': assert F(r['lower'])==F(1,2) and 0<F(r['gap'])<F(1,10000000)
    if k in ('radical','tie'):
        a,b=map(F,r['positive_root_interval'])
        assert a*a<=F(case(k)['radicand'])<b*b and r['identifiable']==(k=='radical')
    if k=='cubic':
        l,u=map(F,r['interval'])
        assert l**3+l<=1<=u**3+u and 0<u-l<=F(1,10**12)
    if k in ('hopf','transcritical','pitchfork'):
        d=case(k)
        assert r['kind']==k and r['critical']==d['critical'] and r['crossing_rate']==d['rate']
        p=F(r['critical'])
        for row,result in zip(d['center'],r['center_and_derivative'],strict=True):
            a,b,c=map(F,row)
            assert list(map(F,result))==[a+p*(b+p*c),b+2*c*p]
    if k=='chain':
        assert r['real_equilibria']==3
        for row in r['points']:
            x,y,z,w=map(F,row)
            assert x**3==x and y==x*x and z==1+x*y and w==z*z-x
    if k in ('mixed','defective'):
        data={(z['real'],z['imag']):(z['algebraic'],z['geometric']) for z in r['roots']}
        assert data==({('-2','0'):(2,1),('0','1'):(1,1),('0','-1'):(1,1)}
                      if k=='defective' else {('1','0'):(1,1),('2','0'):(2,2)})


def run():
    random_controls()
    adversarial()
    errors=[]
    for p in sorted(Path('examples190').glob('*.json')):
        k=p.stem
        print('BEGIN',k,flush=True)
        try:
            src,r=certificate(case(k))
            print(r,flush=True)
            inspect_result(k,r)
            if '--lean' in sys.argv:
                print(replay(src)[-320:],flush=True)
        except Exception:
            traceback.print_exc()
            errors.append(k)
    if errors: raise ValueError(errors)
    if '--lean' not in sys.argv: return
    for k,old,new in [
        ('hopf','theorem transverse : HasDerivAt mu (2:ℝ)','theorem transverse : HasDerivAt mu (3:ℝ)'),
        ('cubic','682327803829/1000000000000','1/2'),
        ('ratio','theorem sharpened (x0 : ℝ) (h : fits x0) : (1/2:ℝ)','theorem sharpened (x0 : ℝ) (h : fits x0) : (1:ℝ)'),
        ('coupled','theorem feasible : fits (1/2:ℝ) (1/2:ℝ)','theorem feasible : fits (0:ℝ) (0:ℝ)'),
        ('radical','35355339/25000000','2'),
        ('chain','system x}.encard = 3','system x}.encard = 4'),
        ('mixed','theorem leftInv : B * P = 1','theorem leftInv : B * P = 0')]:
        src=certificate(case(k))[0]
        assert old in src,(old,k)
        try: replay(src.replace(old,new))
        except ValueError as err:
            assert 'error' in str(err)
            print('PASS rejected mutation',k,flush=True)
        else: raise AssertionError(k)
if __name__=='__main__':run()
