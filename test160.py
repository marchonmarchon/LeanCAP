"""Boundary, failure and mutation checks. Run with assertions enabled."""
from pathlib import Path as P
from certify160 import generate
from classify import verify
from fractions import Fraction as F
import copy,sys,json

def run():
    p=P('examples160')
    def read(k):
        return json.loads((p/(k+'.json')).read_text())
    def reject(d):
        try:generate(json.dumps(d))
        except ValueError:return
        raise AssertionError(d)
    reject(read("jordan")|dict(exact="false"))
    nominal=read('hopf')
    for t in [['-1','0'],['2','0'],['0','3'],[0,0],['0']]:
        reject(nominal|dict(tolerance=t))
    for i in range(2):
        for j in range(4):
            z=copy.deepcopy(nominal)
            z['field'][i][j][0]='7'
            reject(z)
    for k in ['transcritical','pitchfork']:
        reject(read(k)|dict(field=[[['1',1,1],['-1',2,0],['1',0,0]]]))
    v=read('rounding')
    for key,value in [('point',['0']*9),('errors',[['-1']*5]*5),('errors',[]),
                      ('offset',[]),('point',['1']*5)]:
        reject(v|{key:value})
    for path in sorted((p/'published').glob('*.json')):
        src,data=generate(path.read_text())
        if len(data['jacobian'])==3:
            assert data['claim']=='Growing'
        else:
            assert 'nominal_positive_root' in data
    assert generate(json.dumps(v))[1]['real_part']==['-9/2','-3/2']
    print('PASS 21 rejection controls, 12 published model proposals and interval endpoints',flush=True)
    if '--lean' in sys.argv:
        for k,old,new in [('jordan','(4)*z^0','(5)*z^0'),('hopf','199/100','-1'),('rounding','(-3/2)','(-2)'),
                           ('published/LorenzStenflo','(62/11)','(63/11)')]:
            src,_=generate(json.dumps(read(k)))
            verify(src,spectral=True,extension=True)
            print('PASS audit',k,flush=True)
            assert old in src
            try:verify(src.replace(old,new),spectral=True,extension=True)
            except ValueError as error:
                if 'error' not in str(error):raise
            else:raise AssertionError('accepted false certificate')
            print('PASS rejected mutation',k,flush=True)
    # v1.7 closed-box tests. Compare the endpoint rule with all integer
    # triples on small boxes, including mixed-sign and boundary cases.
    from itertools import combinations_with_replacement,product
    intervals=list(combinations_with_replacement(range(-2,3),2))
    def cubic(box):
        return dict(schema='leancap.cubic-box/1',coefficients=[list(map(str,r)) for r in box])
    for box in product(intervals,repeat=3):
        quiet=[min(x,y,z)>=0 and z<=x*y for x,y,z in product(*(range(l,h+1) for l,h in box))]
        try:
            claim=generate(json.dumps(cubic(box)))[1]['claim']
        except ValueError as exc:
            assert 'inconclusive' in str(exc) and any(quiet) and not all(quiet)
        else:
            assert (claim=='Growing' and not any(quiet)) or (claim in ('Quiet','Stable') and all(quiet))
    print('PASS 3375 closed cubic boxes',flush=True)
    if '--lean' in sys.argv:
        for box,claim in [
            ([[-2,-1],[1,2],[1,2]],'Growing'),
            ([[1,2],[-2,-1],[1,2]],'Growing'),
            ([[-1,2],[0,3],['13/2',7]],'Growing'),
            ([[1,2],[2,3],[0,2]],'Quiet')]:
            src,data=generate(json.dumps(cubic(box)))
            assert data['claim']==claim
            verify(src,spectral=True,extension=True)
            print('PASS replay',claim,box,flush=True)
if __name__=='__main__':run()
