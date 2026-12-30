"""Independent checks of the audit reports and corpus."""
import json
import tempfile
from fractions import Fraction as Q
from pathlib import Path
import sympy as sp
from audit170 import analyze, audit, expression, identities
from certify160 import generate

root = Path('examples170')
def read(name):
    return json.loads((root/(name+'.json')).read_text())

gray = read('gray-scott')
chem = read('chemotaxis')
for bad in ['x^2','sin(x)','x[0]','x.y','1/x','x**-2','x**42','x#bad','x;1','x==0',
            'True','unknown','2e-3','x**2**3','x//2','1/0','__import__("os")']:
    try: expression(bad,'python',{'x':sp.Symbol('x')})
    except (ValueError,SyntaxError): pass
    else: raise AssertionError(bad)
assert expression(r'\frac{1}{3}\cdot x^{2}','latex',{'x':sp.Symbol('x')})==sp.Symbol('x')**2/3
for case,changes in [(gray,{'point':['0','0']}),(gray,{'states':['A','A']}),
                     (chem,{'left':chem['left']|{'ranges':{'chi':['1','2']}}}),
                     (gray,{'right':gray['right']|{'source':''}})]:
    try: analyze(case|changes)
    except ValueError: pass
    else: raise AssertionError(changes)
report,models=analyze(gray)
assert report['symbolic_right_minus_left']==['0','0']
assert report['nominal_right_minus_left']==['0','B/10000']
assert report['left']['claim']==report['right']['claim']=='Stable'
assert 'theorem difference1' in identities(gray,models)
for k in ('0.06258','0.06268'):
    assert Q('0.06230')<4*(Q('0.06230')+Q(k))**2
assert analyze(gray|{'right':gray['left']})[0]['equivalent_at_parameters']
report,models=analyze(chem)
assert report['nominal_right_minus_left']==['0','41800*y','-41800*y']
for side,label in [('left','Stable'),('right','Growing')]:
    assert report[side]['claim']==report[side]['robustness']['claim']==label
    for i in range(11):
        M=sp.Matrix(report[side]['matrix']).applyfunc(sp.Rational)
        M[0,1]=sp.Rational(i,100000)
        for c,(a,b) in zip(M.charpoly().all_coeffs()[1:],report[side]['robustness']['coefficient_box']):
            assert sp.Rational(a)<=c<=sp.Rational(b)
with tempfile.TemporaryDirectory() as t:
    out=Path(t)/'out'
    assert audit(root/'gray-scott.json',out,True)['spectra']=='unverified'
    try: audit(root/'gray-scott.json',out,True)
    except ValueError: pass
    else: raise AssertionError('overwrote existing evidence')
    bad=Path(t)/'bad'
    bad.write_text('{"doi":"a","doi":"b"}')
    try: audit(bad,Path(t)/'failed',True)
    except ValueError: pass
    else: raise AssertionError('duplicate accepted')
    assert not (Path(t)/'failed').exists()
cases=read('index')['cases']
assert len(cases)==23 and len({c['doi'].lower() for c in cases+[chem,gray]})==25
assert {c['model'] for c in cases}=={p.stem for p in (root/'corpus').glob('*.json')}
for case in cases:
    model=read('corpus/'+case['model'])
    result=generate(json.dumps(model))[1]
    x=sp.symbols('x:'+str(len(model['point'])))
    v=sp.Matrix([sum(sp.Rational(c)*sp.prod(a**p for a,p in zip(x,e)) for c,*e in row)
                 for row in model['field']])
    at=dict(zip(x,map(sp.Rational,model['point'])))
    assert v.subs(at)==sp.zeros(len(x),1)
    assert v.jacobian(x).subs(at)==sp.Matrix(result['jacobian']).applyfunc(sp.Rational)
print('PASS two paired audits, rejection controls, 22 interval samples and 23 independent Jacobians')
