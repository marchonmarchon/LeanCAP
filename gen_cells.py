import sys,json
name=sys.argv[1]
m=2*json.load(open(name+'.json'))['n']+1
print(f'import LeanCAP.{name}Table\nnamespace LeanCAP.Scale.{name}\nopen Cert Fixed\nset_option maxHeartbeats 0\nset_option maxRecDepth 50000')
print(f'def agree (k : Fin {m}) := decide ((grid k).box (middle data) = some (vals k)) &&\n  allF fun j => decide (jac (grid k) data j = some (J k j))')
for i in range(m):
    print(f'theorem c{i} : agree {i} = true := by decide +kernel')
print('theorem cells : tableOK grid data vals J = true := by\n  apply every\n  intro i\n  fin_cases i')
for i in range(m):
    print(f'  · exact c{i}')
print(f'end LeanCAP.Scale.{name}')
