"""Serialize data and a section normal only. The model equations are in Models.lean."""
import json, sys
name = sys.argv[1]
a = json.load(open(name+'08.json'))
m = len(a['normal'])
def vector(v):
    if len(v)!=m or any(type(x)!=int for x in v):
        raise ValueError('invalid dimensions or data')
    return 'fun i => ['+','.join(str(x<<64) for x in v)+'][i.val]?.getD 0'
print('import LeanCAP.Models\nnamespace LeanCAP.PAL.'+name.capitalize()+'Data\nopen Cert Sparse Code')
if name=='bratu':
    code='(const 0)'
    for i,w in enumerate(a['normal']):
        if w:
            code=f'(plus (times (const {w}) (var {i})) {code})'
    print('def phase : Code 17 := '+code)
    print('def G := bratu phase')
else:
    assert a['normal']==[16,1]
    print('def G := cubic')
for i,c in enumerate(a['pieces']):
    for j,b in enumerate(c['B']):
        print(f'def p{i}b{j} : Fin {m} → ℤ :=',vector(b))
    print(f'def p{i} : Piece {m-1} where')
    print('  d := { c := '+vector(c['x']))
    print('         B := fun i => (['+','.join(f'p{i}b{j}' for j in range(m))+'][i.val]?).getD (fun _ => 0)')
    print('         r := '+str(c['r']<<64)+' }')
    print('  lo :=',c['lo']<<64)
    print('  hi :=',c['hi']<<64)
names=['p'+str(i) for i in range(len(a['pieces']))]
print('def rest := ['+','.join(names[1:])+']')
print('end LeanCAP.PAL.'+name.capitalize()+'Data')
