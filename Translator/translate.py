"""Untrusted capture of a supported source subset."""
import ast,hashlib,re
import ingest3

def propose(data,lang,states):
    if lang not in ('python','matlab','r','julia','sbml','cellml','latex'):
        raise ValueError('Unsupported source language')
    if not 0<len(data)<=150000:raise ValueError('Require 1 to 150000 source bytes')
    if not states or len(states)>32 or len(set(states))!=len(states) or not all(
            re.fullmatch('[A-Za-z][A-Za-z0-9_]*',v) for v in states):
        raise ValueError('Invalid state order')
    if data.startswith(b'\xef\xbb\xbf'):raise ValueError('Unexpected BOM at byte 0')
    bad=re.search(rb'\r(?!\n)',data)
    if bad:raise ValueError('Lone CR at byte '+str(bad.start()))
    text=data.decode('utf-8')
    if lang not in ('cellml','sbml') and not text.isascii():
        raise ValueError('Non-ASCII input at byte '+str(re.search(rb'[^\x00-\x7f]',data).start()))
    if lang=='python':
        token=re.search(r'(?<![\w.])(?:\.\d+|\d+(?:\.\d+)?[Ee][+-]?\d+|\d+_\d+)',re.sub(r'#[^\n]*',lambda m:' '*len(m[0]),text))
        if token:raise ValueError('Unsupported number '+token[0]+' at byte '+str(token.start())+'. Use plain decimal notation.')
    meta,_,_,_=ingest3.source(dict(language=lang,text=text),states)
    case=meta['model']
    used=set()
    guards=[]
    for name,expr in zip(states,case['rhs']):
        raw=expr.strip().replace('^','**')
        tree=ast.parse(raw,mode='eval')
        for t in ast.walk(tree):
            if isinstance(t,ast.Name):used.add(t.id)
            guard=None
            if isinstance(t,ast.BinOp):
                if isinstance(t.op,ast.Div):guard=t.right
                if isinstance(t.op,ast.Pow):
                    from math3 import parse_expr
                    exponent=parse_expr(ast.get_source_segment(raw,t.right),tuple(states+list(case['parameters'])))[0]
                    if exponent.is_negative:guard=t.left
            if isinstance(t,ast.Call) and t.func.id=='log':guard=t.args[0]
            if guard is not None:
                guards.append(dict(owner=name,origin=meta['lines'][name],expression=ast.get_source_segment(raw,guard),
                    condition='positive' if isinstance(t,ast.Call) else 'nonzero',offset=guard.col_offset))
    layout=meta['output_contract']
    blocks=[]
    if lang in ('cellml','sbml'):blocks.append('Native format and unit validation unavailable')
    if lang=='matlab' and layout['form']=='indexed writes':blocks.append('MATLAB column orientation unknown')
    unused=sorted(set(case['parameters'])-used)
    return dict(source_sha256=hashlib.sha256(data).hexdigest(),source_text=text,language=lang,
        state_order=states,review='required',expressions=case['rhs'],parameters=case['parameters'],
        parameter_lines=meta['parameter_lines'],locations=meta['lines'],binding=meta['binding'],
        structured=meta['structured'],units='unchecked',unused_parameters=unused,guards=guards,
        nonzero=meta['nonzero'],domain_history='supported syntax',layout=layout,association_blocks=blocks,
        source_index_base=(0 if lang=='python' else 1) if meta['binding']=='indexed' else None,
        runtime_risks=meta['runtime_risks']+['Runtime arithmetic unchecked. Rounding and cancellation possible.'],
        notice='Review coordinate assignments, unused parameters, domains and units. No runtime or source proof.')
