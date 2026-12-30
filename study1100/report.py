"""Regenerate the human-readable ledger from the independent source check."""
import json,csv,sys
from pathlib import Path
from fractions import Fraction as F

root=Path(__file__).parent
rows=json.loads((root/'pairs.json').read_text())
same=json.loads((root/'matched.json').read_text())
missing=(root/'unmatched.txt').read_text().splitlines()
decisions={'RJ-2022-018':'same forecast, transition variable index changed, output impact unknown',
           'RJ-2025-046':'different data, macro versus simulation',
           'RJ-2024-016':'signature default versus explicit example'}
assert len(set(missing+[r[0] for r in rows]))==270
assert len(rows)==105 and len(missing)==165 and len(same)==82
assert sum(len(x) for x in same.values())==217
with open(sys.argv[1],'x',encoding='utf8',newline='') as out:
    w=csv.writer(out,lineterminator='\n')
    w.writerow(['doi','paper','line','archive','script','line','function','argument','article','script_value','delta','context'])
    for k,a,b,_,_,items,r,_ in rows:
        for fn,key,i,x,j,y in items:
            note='numeric agreement only'
            if [fn,key,i,j] in same.get(k,[]):note='same call suffix'
            if x!=y: note=decisions[k]
            w.writerow(['10.32614/'+k,a,i,b,r,j,fn,key,x,y,str(F(y)-F(x)),note])
