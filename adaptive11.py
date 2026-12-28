"""Discovery regressions for direction, shrinking, seed dimension and prefixes."""
from cap11 import trace,check,load,D
model=load('examples10/sanity.json')
r=trace(model,4,'0.1',1)
assert not r['folds'] and r['charts'][0]['radius']<D*3//10
assert r['charts'][0]['radius']<r['charts'][1]['radius']
print('PASS shrink, regrowth and regular segment')
m=dict(model,equations=['a'],seed=[0,1])
for sign in (-1,1):
    c=trace(m,3,'0.1',sign)
    assert sign*(c['charts'][-1]['center'][1]-c['charts'][0]['center'][1])>0
print('PASS both orientations on parameter axis')
# When exp appears on a branch approaching the upper bound 2,
# every box must lie in the verified domain including its right edge.
m=dict(model,equations=[['+',['exp','a'],['*',-1,'t']]],seed=['1.99','7.315533762309567'])
c=trace(m,10,'0.1',1)
assert all(a['center'][0]+a['radius']<=2*D for a in c['charts'])
print('PASS adaptation near exponential limit')
c=trace(m,5,'0.00325',1,retries=0)
check(c)
assert len(c['charts'])==1 and c['stop']['index']==1 and 'exp' in c['stop']['reason']
print('PASS retained one chart, reported next unsupported exponential interval')
