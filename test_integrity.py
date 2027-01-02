"""Audit 24 acceptance checklist. Run alongside verifyrc.py with assertions enabled."""
import sys, json, tempfile
from pathlib import Path
import sympy as s
import leandog as ld
from leandog.record import read
from leandog.review import decode
base=ld.ROOT
sys.path.insert(0,str(base/'Core'))
from box_hint import propose

def stop(f,*args):
    try:f(*args)
    except (ValueError,TypeError):return True
    raise AssertionError((f,args))

def case(key,*checks):
    assert checks and all(checks),(key,checks)
    print(key,'PASS',flush=True)

def py(text,names='x',lang='python'):
    return ld.worksheet(text.encode(),lang,names.split(','))

def tex(text):
    return py(r'\dot{x}='+text,'x','latex')

def review(w,b,label='stable'):return ld.compare_model(w,b,label,dynamics='continuous')['comparison']

def run():
    x,y,k=s.symbols('x y k')
    sheet=ld.sympy_worksheet
    w=sheet([-x,-y],[x,y],[0,0])
    case('S01',stop(sheet,{x:-x,y:-y},[x,y],[0,0]),w['expressions']==['-x','-y'])
    case('S02',stop(sheet,{-x,-y},[x,y],[0,0]),stop(sheet,[x,y],{x,y},[0,0]))
    case('S03',stop(sheet,[x],{x:3},[0]),stop(sheet,[x],[x],{0:9}))
    case('S04',stop(sheet,[k*x],[x],[0],[(k,1),(k,-1)]))
    case('S05',*[stop(sheet,a,[x,y],[0,0]) for a in (s.Matrix([[x,y]]),s.Matrix([x,y]),s.eye(2))])
    case('S06',*[stop(sheet,[0],[s.Symbol(n)],[0]) for n in ('2*x','x\u200b','x+y')])
    case('S07',sheet([x/x-1],[x],[0])['domain_history'].startswith('unknown'))
    case('S08',sheet([s.Rational(0.1)],[x],[0])['expressions']!=sheet([s.Rational('0.1')],[x],[0])['expressions'])
    case('S09',stop(sheet,[x],[x],[0],{s.Symbol('k',prime=True):9}),stop(sheet,[x],[x],[0],{s.Symbol('k',composite=True):7}))
    case('S10',stop(sheet,[x/k],[x],[0],{k:2}))
    bad=sheet([1-x],[x],[0])
    case('S11',bad['residuals']==['1'],review(bad,b'R 1 0 1 : x 1')=='blocked')
    case('T01',len(py('dx=1/(1/x)')['guards'])==2,py('dx=x**(-2)')['guards'][0]['expression']=='x')
    f='def f(t,v):\n a,b=v\n return [-b,-a]'
    coupled=py(f,'a,b')
    case('T02',stop(py,f,'b,a'),coupled['equations'][1]['owner']==['state','2'])
    case('T03',coupled['expressions']==['-b','-a'],coupled['review']=='required')
    case('T04',stop(py,'du[1]=-u[1]','true','julia'),stop(py,'dydt(1)=-y(1);','t','matlab'))
    case('T05',py('dx=x+y+z\ndy=y\ndz=z','x,y,z')['runtime_risks'])
    case('T06',py('dx=0.1*x')['equations'][0]['tree'][1]==['c','1','10'])
    case('T07',*[stop(py,'dx='+v) for v in ('.1','1e-3','1_000')])
    case('T08',stop(py,'dx=−x'),stop(py,'dx=x\r'),py('dx=x\r\n'))
    case('T09',py('delta=3\ndx=-delta*x')['parameters']=={'delta':'3'})
    case('T10',py('k=3\ndx=-x')['unused_parameters']==['k'])
    case('T11',stop(py,'def f(t,v):\n return -v[0]'))
    case('T12',stop(py,'def f(t,v):\n []=v\n return [-v[0]]'))
    case('T13',stop(py,'dx=x^2'),stop(py,'dx=log(x)'))
    case('T14',py('dydt(1)=-y(1);','x','matlab')['association_blocks'])
    case('T15',stop(py,'dydt=[y(1) -y(2)];','x,y','matlab'),py('dydt=[y(1);-y(2)];','x,y','matlab')['layout']['literal_shape']==[2,1])
    case('X01',stop(py,'xy=3\n'+r'\dot{x}=xy'+'\n'+r'\dot{y}=y','x,y','latex'))
    case('X02',stop(tex,'x^-2'),stop(tex,'x^2^3'),tex('x^{-2}')['guards'])
    case('X03',stop(tex,'2x'),stop(py,'dx=-x','x','latex'))
    xml='<model xmlns="http://www.cellml.org/cellml/2.0#" name="model"><component name="a"><variable name="t" units="second"/><variable name="x" units="dimensionless" initial_value="7"/><math xmlns="http://www.w3.org/1998/Math/MathML"><apply><eq/><apply><diff/><bvar><ci>t</ci></bvar><ci>x</ci></apply><apply><minus/><ci>x</ci></apply></apply></math></component></model>'
    case('X04',stop(py,xml.replace('MathML','Other'),'x','cellml'))
    case('X05',stop(py,xml.replace('<minus/>','<minus/>+99'),'x','cellml'))
    cell=py(xml,'x','cellml')
    case('X06',cell['association_blocks'],'initial_value' in str(cell['structured']),'point' not in cell)
    case('X07',stop(py,xml.replace('</model>','<component/></model>'),'x','cellml'))
    case('C01',*[stop(decode,b'M : 1 1'+suf) for suf in (b'\n',b' ',b'\t')])
    case('C02',stop(decode,b'M : 1 0'),stop(decode,b'M : 1 -1'),decode(b'M : -1 2')['matrix']==[['-1/2']])
    frac=py('dx=1/x-1')
    case('C03',review(frac,b'R 1 1 1 : c 1 1 x 1 / c -1 1 +')=='structural match',review(frac,b'R 1 1 1 : x 1 c 1 1 / c -1 1 +')=='mismatch')
    case('C04',stop(decode,b'R 1 1 1 : x 0'),stop(decode,b'R 1 1 1 : x 1 x 1'))
    case('C05',stop(decode,b'M : 11111111111 1'),stop(decode,b'R 11 0 1 : x 1'))
    case('C06',stop(propose,'I 1 -1 1 1 1 : x 1 x 1 /','enclosed'))
    case('C07',propose('I 1 -2 1 2 1 : x 1 x 1 c -1 1 * +','enclosed')[1]==[['-4','4']])
    square=(base/'Core/examples/expanded.ld').read_text()
    case('C08',propose(square,'isolated')[1]==[['1','1']],propose(square+' c 1 1 /','isolated')[1]==[['1','1']])
    case('C09',propose((base/'Core/examples/empty.ld').read_text(),'isolated')[1]==[],stop(propose,'I 1 -1 1 1 1 : c 0 1','isolated'))
    case('W01',py('dx=x')['revision']!=py('dx=-x')['revision'])
    case('W02',review(w,b'0 1 0 1 : x ; y','growing')=='mismatch',review(w,b'M : -1 1')=='blocked')
    case('W03','Polynomial growth' in ld.evidence.SCOPES['exact-matrix-neutral'])
    w['point'][0]='1'
    case('W04',stop(read,w),stop(read,dict(w)))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    run()
