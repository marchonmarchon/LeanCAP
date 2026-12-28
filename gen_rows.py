import sys,json
name=sys.argv[1]
m=2*json.load(open(name+'.json'))['n']+1
print(f'import LeanCAP.{name}Table\nimport LeanCAP.Columns\nnamespace LeanCAP.Scale.{name}\nopen Cert Fixed\nset_option maxHeartbeats 0\nset_option maxRecDepth 50000')
print('theorem pattern_ok : colOK J cols = true := by decide +kernel')
for i in range(m):
    print(f'theorem r{i} : sparseRow data vals J cols {i} = true := by decide +kernel')
print('theorem rows : allF (sparseRow data vals J cols) = true := by\n  apply every\n  intro i\n  fin_cases i')
for i in range(m):
    print(f'  · exact r{i}')
print(f'end LeanCAP.Scale.{name}')
