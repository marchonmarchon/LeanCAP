"""Additional search-only checks. No Lean result is claimed by this script."""
from cap10 import discover, validate, MODEL, D

for e in [0, 'x', ['+', ['*','x','x'],1], ['+', ['exp','x'],'t']]:
    model = dict(schema=MODEL,states=['x'],parameter='t',equations=[e],
                 seed=[3, -20] if e==['+', ['exp','x'],'t'] else [0,0])
    try:
        discover(model)
    except ValueError as exc:
        print('PASS inconclusive',e,exc)
    else:
        raise AssertionError('unexpected certificate')

# A three-state model. At u = -1, v = 2, w = 1, t = 0 the state null
# vector is (1, -2, 0), so the middle coordinate is the preferred pivot.
m = dict(schema=MODEL,states=['u','v','w'],parameter='t',
         equations=[['+', ['*',2,'u'],'v'], ['+','w',-1],
                    ['+', ['*',['+','u','w'],['+','u','w']], 't']],
         seed=['-1.01',2,1,0])
c = discover(m)
validate(c)
assert c['pivot']==1 and c['center']==[-D,2*D,D,-D//2,D,0,0]
print('PASS three-state numerical search and independent interval check')
