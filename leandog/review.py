"""Independent .ld decoder. Compares transcription, never assigns a proof."""
import re
from fractions import Fraction as F
from .record import read,number,digest,wire,_capture
from .validation import coefficients,spectrum

def need(ok,message):
    if not ok:raise ValueError(message)

def decode(model):
    need(type(model)==bytes,'Use original literal bytes')
    bad=re.search(rb'[^ -~]|  |^ | $',model)
    if bad:raise ValueError('Require single-spaced ASCII. Check byte '+str(bad.start()))
    raw=model.decode('ascii')
    tag=raw[0] if raw.startswith(('M ','I ','R ','P ')) else 'planar'
    large=tag=='M' and raw.count(';')>=3
    if not large:
        limit=8192 if tag in ('I','R','P') else 1024
        need(len(raw)<=limit,f'Literal exceeds {limit} bytes')
        need(limit==8192 or len(raw.split())<=128,'Literal exceeds 128 tokens')
    head,sep,body=raw.partition(' : ')
    need(sep,'Missing spaced colon')
    fields=head.split()
    rows=body.split(' ; ')
    def integer(t):
        need(re.fullmatch('-?[0-9]{1,10}',t),'Expected integer up to ten digits. Use numerator denominator pairs.')
        return int(t)
    def rational(a,b):
        n,d=integer(a),integer(b)
        need(d>0,'Expected positive denominator')
        return F(n,d)
    def pairs(tokens,n):
        need(len(tokens)==2*n,'Require one numerator denominator pair per entry')
        return [str(rational(a,b)) for a,b in zip(tokens[::2],tokens[1::2])]
    result=dict(kind=tag,model_sha256=digest(model))
    if tag=='M':
        n=len(rows)
        need(head=='M','Expected M : and square rows')
        mat=[pairs(r.split(),n) for r in rows]
        if n>10:
            need(len({j>i for i,row in enumerate(mat) for j,x in enumerate(row) if j!=i and F(x)})<=1,
                 'Dense matrices limited to order 10')
        return dict(result,matrix=mat,dimension=n)
    if tag=='planar':n=2
    else:
        need(len(fields)>=2,'Missing dimension')
        n=integer(fields[1])
        need((3 if tag=='P' else 1)<=n<=10,'Dimension outside admitted range')
        fields=fields[2:]
    result['dimension']=n
    if tag=='I':
        vals=pairs(fields,2*n)
        result['box']=[vals[i:i+2] for i in range(0,len(vals),2)]
        need(all(F(a)<=F(b) for a,b in result['box']),'Reversed interval')
    else:result['point']=pairs(fields,n)
    need(len(rows)==(1 if tag=='I' else n),'Equation count does not match dimension')
    def expression(row):
        stack=[]
        tokens=iter(row.split())
        for t in tokens:
            if t=='c':stack.append(number(rational(next(tokens,''),next(tokens,''))))
            elif t in ('x','y') and tag=='planar':stack.append(['state','1' if t=='x' else '2'])
            elif t=='x':
                i=integer(next(tokens,''))
                need(1<=i<=n,'Use one-based state indices')
                stack.append(['state',str(i)])
            else:
                need((t in ('+','*') or (t=='/' and tag in ('R','I'))) and len(stack)>=2,'Invalid postfix operator or stack')
                b=stack.pop()
                stack[-1]=[t,stack[-1],b]
        need(len(stack)==1,'Postfix stack must have exactly one result')
        return stack[0]
    result['trees']=[expression(r) for r in rows]
    return result

def display(t,names):
    if t[0]=='c':
        value=str(F(int(t[1]),int(t[2])))
        return '('+value+')' if '/' in value or value.startswith('-') else value
    if t[0]=='state':return names[int(t[1])-1]
    if len(t)==2:return t[0]+'('+display(t[1],names)+')'
    return '('+display(t[1],names)+' '+t[0]+' '+display(t[2],names)+')'

def compare_model(sheet,model,label,*,dynamics='unknown',target=None):
    if target is not None:
        need(sheet is not None,'A target requires a source worksheet')
        need(type(target)==dict and set(target)-{'units','parameter_sha256'}=={'locator','point','parameters','states'},'Target needs locator, point, states and parameters')
        need(type(target['locator']) is str and target['locator'].strip()
             and type(target['parameters']) is dict
             and all(type(target[k]) is list and target[k]
                     and all(type(v) is str and v.strip() for v in target[k])
                     for k in ('states','point'))
             and len(target['states'])==len(target['point']),'Invalid target fields')
        if 'units' in target:need(type(target['units']) is dict,'Invalid units')
        if 'parameter_sha256' in target:need(type(target['parameter_sha256']) is str,'Invalid parameter digest')
    literal=decode(model)
    kind=literal['kind']
    need(type(label)==str and label in (('isolated','enclosed') if kind=='I' else ('stable','growing','neutral')),'Wrong claim kind')
    need(label!='isolated' or literal['dimension']==1,'Isolation requires one dimension')
    data=read(sheet) if sheet is not None else None
    rows=[]
    names=['x','y'] if kind=='planar' else ['x'+str(i+1) for i in range(literal['dimension'])]
    blocks=[]
    if sheet is not None:need(data.get('schema')=='leandog.untrusted-proposal/2','Recapture worksheet')
    if data:
        if 'source_text' in data:
            from . import worksheet
            fresh=worksheet(data['source_text'].encode(),data['language'],data['state_order'],context=data.get('profile_context'))
            need(wire(read(fresh))==wire(data),'Source recapture mismatch')
        blocks=list(data.get('association_blocks',[]))+data['reader_blocks']
        if type(dynamics)!=str or dynamics!='continuous':
            blocks.append('Only explicitly selected continuous-time ODEs can be associated')
        if data.get('source_kind')=='matrix':
            from .validation import matrix_label
            if kind!='M':blocks.append('A matrix export compares only with an M literal')
            if target is not None:blocks.append('A field target cannot validate a matrix export. Use a separate export locator.')
            exact=data['matrices']['A']
            same=exact==literal.get('matrix')
            predicted=None
            if same and not blocks:
                predicted=matrix_label(exact)
                if predicted!=label:blocks.append('Matrix precheck disagrees with label')
            return _capture(dict(schema='leandog.review/1',scope='Declared numeric A only. No feedback, timebase or program proof.',
                comparison='blocked' if blocks else 'structural match' if same else 'mismatch',review='pending',
                literal=literal,claim=label,revision=data['revision'],states=data['state_order'],context=data['profile_context'],locations=data['locations'],
                blocks=blocks,spectral_precheck=predicted,source_sha256=data['source_sha256'],rows=exact,
                translation_verified=False,paper_verified=False,runtime_verified=False))
        if target is not None:
            ctx=data.get('profile_context',{})
            if any(ctx.get(k)!=target.get(k) for k in ('units','parameter_sha256')) or ('locator' in ctx and target['locator']!=ctx['locator']):
                blocks.append('Target provenance or units differ')
            if not (type(target['locator'])==str and target['locator'].strip() and
                    target['states']==data['state_order'] and target['point']==literal.get('point') and
                    target['parameters']==data.get('original_parameters',data['parameters']) and data['language']!='sympy'):
                blocks.append('Source target or provenance mismatch')
        if kind in ('I','M'):blocks.append('A field cannot establish this scalar or matrix claim')
        if kind=='planar' and data['state_order']!=['x','y']:blocks.append('Planar coordinates require x,y order')
        if len(data['equations'])!=literal['dimension']:blocks.append('Dimension mismatch')
        elif kind not in ('I','M','planar'):names=data['state_order']
        if data.get('equilibrium_status')=='nonzero residual':blocks.append('Nonzero equilibrium residual')

    for i,tree in enumerate(literal.get('trees',[])):
        eq=data['equations'][i] if data and i<len(data['equations']) and kind!='I' else None
        rows.append(dict(owner=names[i] if kind!='I' else 'scalar',literal=display(tree,names),
                         worksheet=display(eq['tree'],data['state_order']) if eq else None,
                         same=eq['tree']==tree if eq else None))
        if eq and not blocks:
            try:
                rows[-1]['same']=coefficients(eq['tree'],literal['dimension'])==coefficients(tree,literal['dimension'])
                rows[-1]['method']='Exact rational coefficients'
            except ValueError as exc:
                if kind!='R' or str(exc)!='Preserve original denominator':
                    blocks.append(str(exc))
                else:
                    rows[-1]['method']='Original rational trees including divisors'
    predicted=None
    point=data.get('point') if data else None
    mismatch=any(row['same'] is False for row in rows) or (point is not None and point!=literal.get('point'))
    if data and not blocks and not mismatch:
        try:
            predicted=spectrum(literal)
            if data['language'] in ('python','r','julia'):
                from .native import probes
                probes([r['tree'] for r in data['equations']],literal['point'])
            if predicted!=label:blocks.append('Requested label disagrees with exact spectral precheck')
        except (ValueError,ArithmeticError,RecursionError) as exc:blocks.append(str(exc))
    comparison='detached'  if data is None else 'blocked' if blocks else 'mismatch' if mismatch else 'structural match'
    result=dict(context=data.get('profile_context') if data else None,locations=data.get('locations') if data else None,dynamics=dynamics,target=target,model_text=model.decode('ascii'),
        spectral_precheck=predicted,syntax_check=data['syntax_check'] if data else None,
        scope=('Supplied SymPy object only. Prior domain unknown.' if data and data['language']=='sympy' else
               'Exact reinterpretation only. Runtime and original scientific intent unverified.'),
        source_sha256=data.get('source_sha256') if data else None,
        states=data['state_order'] if data else None,parameters=data.get('original_parameters',data['parameters']) if data else None,
        runtime_verified=False,paper_verified=False,domain_history=data['domain_history'] if data else None,
        guards=data['guards'] if data else [],unused_parameters=data.get('unused_parameters',[]) if data else [],
        schema='leandog.review/1',literal=literal,claim=label,rows=rows,comparison=comparison,
        revision=data['revision'] if data else None,blocks=blocks,review='pending',
        point_source=point if point is not None else 'user-entered target' if target else 'literal only',translation_verified=False,
        notice='Only ordered equations and supplied coordinates compared. Check units, time, guards, point, unused parameters and intended assignment. No source proof.')
    return _capture(result)

def acknowledge(review):
    data=read(review)
    need(data.get('schema')=='leandog.review/1' and data['comparison']=='structural match','Review blocked')
    return _capture(dict(data,review='acknowledged, identity unchecked',review_id=digest(wire(data))))

