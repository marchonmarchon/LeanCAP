"""Offline mutations and model-specific rational cross-checks."""
from cap11 import load,check,D,emit
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import json,subprocess,sys,tempfile,shutil


def reject(c,label):
    try:
        check(c)
    except ValueError as e:
        print('PASS reject',label,str(e))
        return
    raise AssertionError(label)


def interval(d,i,scale=1):
    return tuple(F((d['center'][i]+s*d['radius'])*scale,D) for s in (-1,1))


def test():
    for m in ('coupled','cubic'):
        c=load('examples11/'+m+'.path.json')
        check(c)
        assert Path('examples11/'+m+'.lean').read_text()==emit(c)
        assert c['stop'] is None and not c['unresolved']
        assert len(c['folds'])==(2 if m=='cubic' else 1)
        assert len({tuple(a['normal']) for a in c['charts']})==len(c['charts'])
        for label,change in [
            ('removed chart',lambda x:x['charts'].pop(1)),
            ('seam substitution',lambda x:x['seams'].__setitem__(0,x['seams'][-1])),
            ('gap despite matching counts',lambda x:(x['charts'].pop(1),x['seams'].pop(1),x.update(requested=len(x['charts'])))),
            ('zero normal',lambda x:x['charts'][0].update(normal=[0]*len(x['charts'][0]['normal']))),
            ('inverse',lambda x:x['charts'][0]['inverse'].__setitem__(0,[0]*len(x['charts'][0]['center']))),
            ('interval',lambda x:x['charts'][0].update(hi=x['charts'][0]['lo'])),
            ('false completion',lambda x:x.update(requested=1000)),
            ('misplaced fold',lambda x:x['folds'][0].update(chart=len(x['charts'])-1)),
            ('false fold center',lambda x:x['folds'][0]['certificate']['center'].__setitem__(0,0)),
            ('duplicate fold',lambda x:x['folds'].append(x['folds'][0]))]:
            d=deepcopy(c)
            change(d)
            reject(d,m+' '+label)
        if m=='cubic':
            assert c['model']['equations']==[['+',['+',['*',['*','x','x'],'x'],['*',-1,'x']],['*',16,'p']]]
            for sign,item in zip((-1,1),c['folds'],strict=True):
                # 3x^2 = 1, 1728p^2 = 1, v = 1.
                w=item['certificate']
                assert w['pivot']==0
                for j,k in [(0,3),(2,1728)]:
                    l,h=sorted(interval(w,j,sign))
                    assert 0<l and k*l*l<1<k*h*h
                a,b=interval(w,1)
                assert a<1<b
            print('PASS both cubic boxes enclose the exact signed roots')
        else:
            w=c['folds'][0]['certificate']
            with tempfile.TemporaryDirectory() as td:
                for file in ('crosscheck.py','coupled.json'):
                    shutil.copy(Path('examples10')/file,td)
                (Path(td)/'coupled.fold.json').write_text(json.dumps(w))
                subprocess.run([sys.executable,'-S','crosscheck.py'],cwd=td,check=True)
            print('PASS continuation recovered independent coupled witness')


if __name__=='__main__':
    test()
