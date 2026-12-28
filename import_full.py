"""Import just the signed integer center and approximate inverse at scale 2^192."""
import json
import sys
with open(sys.argv[1]) as src:
    c = json.load(src)
m = 2*c['n']+1
def vector(xs):
    if len(xs) != m or any(type(t) != int for t in xs):
        raise ValueError('invalid vector')
    return 'fun i => ['+','.join(str(t<<64) for t in xs)+'][i.val]?.getD 0'
if len(c['B']) != m:
    raise ValueError('invalid matrix')
print('import LeanCAP.CheckSystem\nnamespace LeanCAP.Cert')
for i, b in enumerate(c['B']):
    print(f'def B{i} : Fin {m} → ℤ :=',vector(b))
print(f'def witness : Data {m} where')
print('  c :=',vector(c['x']))
print('  B := fun i => (['+','.join('B'+str(i) for i in range(m))+'][i.val]?).getD (fun _ => 0)')
print('  r := 2^176\nend LeanCAP.Cert')
