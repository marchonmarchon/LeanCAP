import json,sys
name=sys.argv[1]
if name == "RD": print("import LeanCAP.Reaction")
c=json.load(open(name+'.json'))
m=2*c['n']+1
print('import LeanCAP.Bench\nnamespace LeanCAP.Scale.'+name+'\nopen Cert')
def vector(xs):
    if len(xs)!=m or not all(type(x)==int for x in xs):
        raise ValueError('bad dimension')
    return 'fun i => ['+','.join(str(x<<64) for x in xs)+'][i.val]?.getD 0'
if len(c['B'])!=m:
    raise ValueError('bad matrix')
for i,b in enumerate(c['B']):
    print(f'def b{i} : Fin {m} → ℤ :=',vector(b))
print(f'def data : Data {m} where')
print('  c :=',vector(c['x']))
print('  B := fun i => (['+','.join('b'+str(i) for i in range(m))+'][i.val]?).getD (fun _ => 0)')
print('  r := 2^176\nend LeanCAP.Scale.'+name)
