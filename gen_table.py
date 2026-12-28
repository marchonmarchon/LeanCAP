import sys,json
name=sys.argv[1]
m=2*json.load(open(name+'.json'))['n']+1
a={}
for line in sys.stdin:
    i,j,b=line.split()
    if 'ERROR' in b: raise ValueError('out of domain')
    a[int(i),int(j)]=b
print(f'import LeanCAP.Cached\nimport LeanCAP.{name}Data\nnamespace LeanCAP.Scale.{name}\nopen Cert Fixed')
print(f'def vals : Fin {m} → Box := fun i => ['+','.join(a[i,-1] for i in range(m))+'][i.val]?.getD (point 0)')
for i in range(m):
    print(f'def j{i} (j : Fin {m}) : Box :=')
    for k in range(m):
        if (i,k) in a:
            print(f'  if j.val = {k} then {a[i,k]} else')
    print('  point 0')
print(f'def J : Fin {m} → Fin {m} → Box := fun i => (['+','.join('j'+str(i) for i in range(m))+'][i.val]?).getD (fun _ => point 0)')
print(f'def cols (j : Fin {m}) : List (Fin {m}) := ([')
print(',\n'.join('  ['+','.join(str(i) for i in range(m) if (i,j) in a)+']' for j in range(m)))
print('  ][j.val]?).getD []')
print(f'end LeanCAP.Scale.{name}')
