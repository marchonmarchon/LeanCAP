"""Serialize optional memoization data. Lean rechecks all cells."""
import sys
a = {}
for line in sys.stdin:
    i,j,b = line.split()
    a[int(i), int(j)] = b
print('import LeanCAP.Cached\nnamespace LeanCAP.Cert\nopen Fixed')
print('def values : Fin 33 → Box := fun i => ['+','.join(a[i,-1] for i in range(33))+'][i.val]?.getD (point 0)')
for i in range(33):
    print(f'def J{i} (j : Fin 33) : Box :=')
    for k in range(33):
        if (i,k) in a:
            print(f'  if j.val = {k} then {a[i,k]} else')
    print('  point 0')
print('def slopes : Fin 33 → Fin 33 → Box := fun i => (['+','.join('J'+str(i) for i in range(33))+'][i.val]?).getD (fun _ => point 0)')
print('end LeanCAP.Cert')
