"""Adversarial schema tests and independent reference cases."""
from fractions import Fraction as F
from cap11 import check,load,trace,D
from counting import count_source

def rejects(c):
    try:
        check(c)
    except ValueError:
        return
    raise AssertionError('invalid metadata accepted')

old=load('examples110/hidden.path.json')
check(old)
for u in [['bad',999],[False],[2],['hi','lo'],['hi',1],[0,0],[0,'lo']]:
    rejects(dict(old,unresolved=u))
for stop in [False,{},dict(index=True,reason='bad'),dict(index=0,reason='bad'),dict(index=1,reason=' ')]:
    rejects(dict(old,requested=2,stop=stop))
check(dict(old,requested=2,stop=dict(index=1,reason='budget'),unresolved=['lo',0]))
orig=load('examples110/hidden.json')
fresh=trace(orig,1,'0.02',1)
assert fresh == load('examples110/restored.json')
assert dict(fresh,folds=[])==old
assert count_source(old)[1]==count_source(fresh)[1]==2
for w,x in zip(fresh['folds'],[F(1,200),F(7,1000)],strict=True):
    t=x-F(3,500)
    assert 3*t*t==F(3,10**6) and 6*t!=0
    z=w['certificate']
    for i,v in enumerate([x,1,t**3-F(3,10**6)*t]):
        assert abs(z['center'][i]-v*D)<z['radius']
for filename in ['examples11/coupled.path.json']:
    try:
        count_source(load(filename))
    except ValueError as e:
        assert 'unresolved' in str(e)
    else:
        raise AssertionError('unsupported count accepted')
for e in [['*','x',['*','x','x']],0]:
    model=dict(orig,equations=[['+',e,['*',-1,'p']]])
    try:
        count_source(dict(old,model=model))
    except ValueError as exc:
        assert 'unresolved' in str(exc)
    else:
        raise AssertionError('degenerate count accepted')
print('PASS exact comparison, empty-list independence, invalid diagnostics and unsupported counts')
