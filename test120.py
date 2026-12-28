"""Regeneration, unsupported reductions, incomplete lists and source checks."""
from pathlib import Path
from cap11 import check, trace, emit, load
from counting import count_source
from graph_count import reduce_graph

def unresolved(c):
    try:
        count_source(c)
    except ValueError as exc:
        assert 'unresolved' in str(exc)
    else:
        raise AssertionError('unexpected count')

if not __debug__:
    raise SystemExit('Enable Python assertions')
for f,name,charts,step,total in [
    ('examples11/cubic','Cubic',8,'0.19',2),
    ('examples120/lift','Lift',1,'0.02',2),
    ('examples120/mixed','Mixed',1,'0.02',2),
    ('examples120/quartic','Quartic',1,'0.02',3),
    ('rc/rational','Rational',3,'0.03',1)]:
    m=load(f+'.json')
    c=trace(m,charts,step,1)
    assert c==load(f+'.path.json')
    partial=dict(c,folds=c['folds'][:-1])
    check(partial)
    unresolved(partial)
    ext,k=count_source(c)
    assert k==total
    b,e=emit(c).rsplit('\nend ',1)
    src='import LeanCAP.GraphCount\n'+b+'\n'+ext+'\nend '+e
    assert src==Path('examples120',name+'.lean').read_text(),name
    print('PASS',name,'regenerated, partial list refused')
assert reduce_graph(load('examples120/mixed.json'),details=True)[1] is False
assert reduce_graph(load('examples120/lift.json'))==reduce_graph(load('examples120/mixed.json'))
unresolved(load('examples11/coupled.path.json'))
# An implicit circle has no global polynomial graph p(x).
circle=dict(load('examples11/cubic.json'),equations=[['+',['+',['*','x','x'],['*','p','p']],-1]])
assert reduce_graph(circle) is None
print('PASS unsupported systems unresolved')
