"""Cross-check a local copy of the pinned dysts snapshot without importing it."""
import ast
import json
from pathlib import Path
import sys
import sympy as sp
from audit170 import expression, number

def check(root):
    examples = Path(__file__).resolve().parent/'examples170'
    index = json.loads((examples/'index.json').read_text())
    text = (root/'dysts/flows.py').read_text()
    classes = {n.name:n for n in ast.parse(text).body if isinstance(n,ast.ClassDef)}
    metadata = json.loads((root/'dysts/data/chaotic_attractors.json').read_text(),parse_float=str)
    for case in index['cases']:
        key = case['model']
        meta = metadata[key]
        assert meta['doi']==case['doi']
        assert {k:number(str(v)) for k,v in meta['parameters'].items()}=={
            k:number(v) for k,v in case['parameters'].items()}
        method, = [n for n in classes[key].body if isinstance(n,ast.FunctionDef) and n.name=='_rhs']
        args = [n.arg for n in method.args.args]
        assert args[:args.index('t')]==case['states']
        assert set(args[args.index('t')+1:])==set(case['parameters'])
        symbols = {k:sp.Symbol(k) for k in args if k!='t'}
        xs = [symbols[x] for x in case['states']]
        params = {symbols[k]:number(v) for k,v in case['parameters'].items()}
        model = json.loads((examples/'corpus'/(key+'.json')).read_text())
        assert [a.targets[0].id for a in method.body[:-1]]==[n.id for n in method.body[-1].value.elts]
        for row,assignment in zip(model['field'],method.body[:-1],strict=True):
            rhs = ast.get_source_segment(text,assignment.value)
            field = expression(rhs,'python',symbols).subs(params)
            supplied = sum(number(c)*sp.prod(x**n for x,n in zip(xs,e,strict=True)) for c,*e in row)
            assert sp.expand(field-supplied)==0, key
    print('PASS',len(index['cases']),'dysts source comparisons')

if __name__=='__main__':
    check(Path(sys.argv[1]))
