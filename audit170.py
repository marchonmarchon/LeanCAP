"""Compare transcribed polynomial models and replay local spectral certificates."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import tempfile

from classify import strict


def require(ok, message):
    if not ok:
        raise ValueError(message)


def number(s):
    import sympy as sp
    require(type(s) is str and re.fullmatch(r'-?[0-9]{1,12}(?:\.[0-9]{1,12}|/[1-9][0-9]{0,11})?', s),
            'use exact rational strings or fixed decimals')
    return sp.Rational(s)


def expression(source, language, names, *, tree=False):
    """Non-executing scalar expression reader. Bound expansion before multiplying."""
    import sympy as sp
    require(type(source) is str and 0 < len(source) <= 512 and source.isascii(), 'bad expression')
    s = source.strip()
    if language == 'latex':
        s = s.replace(r'\cdot', '*').replace(r'\times', '*')
        for _ in range(8):
            s = re.sub(r'\\frac\{([^{}]+)\}\{([^{}]+)\}', r'((\1)/(\2))', s)
        s = s.replace('{','(').replace('}',')')
    if language == 'matlab':
        s = s.replace('.*','*').replace('.^','^').replace('./','/')
    require(language in ('latex','matlab','r','python'), 'unsupported language')
    if language != 'python':
        require('**' not in s, 'use ^')
        s = s.replace('^','**')
    require(re.fullmatch(r'[A-Za-z0-9_+*/(). \t-]+',s), 'unsupported characters')
    root = ast.parse(s, mode='eval')
    symbols = tuple(names.values())
    def visit(node):
        if isinstance(node, ast.Name) and node.id in names:
            return sp.Poly(names[node.id], *symbols, domain=sp.QQ)
        if isinstance(node, ast.Constant) and type(node.value) in (float,int):
            return sp.Poly(number(ast.get_source_segment(s,node)), *symbols, domain=sp.QQ)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op,(ast.USub,ast.UAdd)):
            a = visit(node.operand)
            return -a if isinstance(node.op,ast.USub) else a
        require(isinstance(node,ast.BinOp),'only scalar polynomials are supported')
        a = visit(node.left)
        if isinstance(node.op,ast.Pow):
            e = node.right
            require(isinstance(e,ast.Constant) and type(e.value) is int and 0<=e.value<=4,
                    'expected integer power 0 to 4')
            require(a.total_degree()*e.value<=8 and len(a.terms())**e.value<=4096,'power too large')
            result = a**e.value
        else:
            b = visit(node.right)
            if isinstance(node.op,ast.Add): result = a+b
            elif isinstance(node.op,ast.Sub): result = a-b
            elif isinstance(node.op,ast.Mult):
                require(len(a.terms())*len(b.terms())<=4096,'product too large')
                result = a*b
            elif isinstance(node.op,ast.Div) and b.total_degree()==0 and not b.is_zero:
                result = a.mul_ground(1/b.LC())
            else: raise ValueError('expected polynomial with constant denominators')
        require(result.total_degree()<=8 and len(result.terms())<=128 and
                all(max(int(c.p).bit_length(),int(c.q).bit_length())<=256 for c in result.coeffs()),
                'polynomial exceeds audit budget')
        return result
    value = visit(root.body).as_expr()
    return (s,root.body) if tree else value


def interval(poly, bounds):
    """Natural interval extension of expanded rational polynomials."""
    import sympy as sp
    lo = hi = sp.S.Zero
    for powers,c in sp.Poly(poly,*bounds,domain=sp.QQ).terms():
        l = h = c
        for (a,b),e in zip(bounds.values(),powers):
            for _ in range(e):
                products = (l*a,l*b,h*a,h*b)
                l,h = min(products),max(products)
        lo,hi = lo+l,hi+h
    return [str(lo),str(hi)]


def analyze(case):
    import sympy as sp
    from certify160 import generate
    require(set(case)=={'schema','doi','states','point','left','right'} and
            case['schema']=='leancap.audit/1','invalid audit schema')
    require(isinstance(case['doi'],str) and re.fullmatch(r'10\.[0-9]{4,9}/\S+',case['doi']),'missing DOI')
    states = case['states']
    require(type(states) is list and len(states) in (2,3),'expected two or three states')
    require(type(case['point']) is list and len(case['point'])==len(states),'point dimension')
    point = list(map(number,case['point']))
    report = {'doi':case['doi'],'states':states,'point':list(map(str,point))}
    fields,forms,models = [],[],{}
    for side in ('left','right'):
        d = case[side]
        require(type(d) is dict and {'source','language','rhs','parameters'}<=set(d)<=
                {'source','language','rhs','parameters','ranges'}, 'unexpected source format')
        require(type(d['source']) is str and d['source'].strip(),'missing source locator')
        params = d['parameters']
        require(type(params) is dict and len(params)<=12,'parameter limit')
        labels = states+list(params)
        require(all(type(k) is str and re.fullmatch('[A-Za-z][A-Za-z0-9_]{0,31}',k)
                    for k in labels) and len(set(labels))==len(labels),'invalid or repeated symbol')
        names = {k:sp.Symbol(k) for k in labels}
        xs = [names[x] for x in states]
        values = {names[k]:number(v) for k,v in params.items()}
        require(type(d['rhs']) is list and len(d['rhs'])==len(xs),'component count')
        generic = [expression(t,d['language'],names) for t in d['rhs']]
        forms.append(generic)
        field = [sp.expand(t.subs(values)) for t in generic]
        fields.append(field)
        rows = [[[str(c),*powers] for powers,c in sp.Poly(t,*xs).terms() if c] for t in field]
        model = dict(schema='leancap.spectrum/1',point=report['point'],field=rows)
        result = generate(json.dumps(model))[1]
        models[side] = model
        report[side] = dict(source=d['source'],parameters=params,**result)
        if 'ranges' in d:
            ranges = d['ranges']
            require(type(ranges) is dict and ranges and ranges.keys()<=params.keys() and len(xs)==3,
                    'ranges require named cubic parameters')
            bounds = {}
            for k,v in ranges.items():
                require(type(v) is list and len(v)==2,'expected endpoint pair')
                a,b = map(number,v)
                require(a<=values[names[k]]<=b,'nominal value outside range')
                bounds[names[k]] = (a,b)
            free = sp.Matrix(generic).subs({k:v for k,v in values.items() if k not in bounds})
            at = dict(zip(xs,point))
            require(all(sp.expand(t)==0 for t in free.subs(at)),'moving equilibrium unsupported')
            coeff = free.jacobian(xs).subs(at).charpoly().all_coeffs()[1:]
            box = [interval(c,bounds) for c in coeff]
            m = dict(schema='leancap.cubic-box/1',coefficients=box)
            try: claim = generate(json.dumps(m))[1]['claim']
            except ValueError as exc:
                if 'inconclusive' not in str(exc): raise
                claim = 'Inconclusive'
            else: models[side+'Box'] = m
            report[side]['robustness'] = dict(ranges=ranges,coefficient_box=box,claim=claim)
    def diff(pair):
        return [str(sp.expand(b-a)) for a,b in zip(*pair)]
    report['symbolic_right_minus_left'] = diff(forms)
    report['nominal_right_minus_left'] = diff(fields)
    report['equivalent_at_parameters'] = fields[0]==fields[1]
    a,b = (case[k]['parameters'] for k in ('left','right'))
    report['parameter_changes'] = {k:[a.get(k),b.get(k)] for k in sorted(a.keys()|b.keys())
                                   if k not in a or k not in b or number(a[k])!=number(b[k])}
    report['classification_changed'] = report['left']['claim']!=report['right']['claim']
    return report,models


def identities(case, models):
    """Emit the original expression tree with rational parameters and the canonical field."""
    import sympy as sp
    xs = case['states']
    variables = {k:f'x{i}' for i,k in enumerate(xs)}
    args = ' '.join(variables.values())
    lines = ['namespace ModelComparison','set_option maxHeartbeats 1500000']
    polys = []
    for side in ('left','right'):
        d = case[side]
        symbols = {k:sp.Symbol(k) for k in xs+list(d['parameters'])}
        def emit(node):
            if isinstance(node,ast.Name):
                return variables[node.id] if node.id in variables else f"({number(d['parameters'][node.id])}:ℝ)"
            if isinstance(node,ast.Constant):
                return f'({number(ast.get_source_segment(source,node))}:ℝ)'
            if isinstance(node,ast.UnaryOp):
                a = emit(node.operand)
                return f'(-{a})' if isinstance(node.op,ast.USub) else a
            if isinstance(node.op,ast.Pow):
                return f'({emit(node.left)}^{node.right.value})'
            op = {ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Div:'/'}[type(node.op)]
            return f'({emit(node.left)} {op} {emit(node.right)})'
        side_poly = []
        for i,rhs in enumerate(d['rhs']):
            source,tree = expression(rhs,d['language'],symbols,tree=True)
            term = emit(tree)
            poly = sum((sp.Rational(c)*sp.prod(symbols[x]**e for x,e in zip(xs,powers))
                        for c,*powers in models[side]['field'][i]),sp.S.Zero)
            side_poly.append(poly)
            canonical = render(poly,[symbols[x] for x in xs])
            lines += [f'noncomputable def {side}{i} ({args} : ℝ) : ℝ := {term}',
                      f'theorem normalize_{side}{i} ({args} : ℝ) : {side}{i} {args} = {canonical} := by',
                      f'  unfold {side}{i}; ring']
        polys.append(side_poly)
    for i,(a,b) in enumerate(zip(*polys)):
        delta = render(b-a,[symbols[x] for x in xs])
        lines.extend([f'theorem difference{i} ({args} : ℝ) : right{i} {args} - left{i} {args} = {delta} := by',
                      f'  rw [normalize_right{i}, normalize_left{i}] <;> ring'])
    return '\n'.join(lines+['end ModelComparison',''])


def render(poly,xs):
    import sympy as sp
    terms = []
    for ex,c in sp.Poly(poly,*xs).terms():
        if c:
            terms.append(f'({c}:ℝ)'+''.join(f'*x{i}^{k}' for i,k in enumerate(ex) if k))
    return ' + '.join(terms) or '(0:ℝ)'


def audit(path,out,preview=False):
    from batch160 import batch
    from certify160 import generate
    raw = path.read_bytes()
    require(len(raw)<=65536,'audit input too large')
    case = json.loads(raw.decode(),object_pairs_hook=strict)
    report,models = analyze(case)
    lemmas = identities(case,models)
    report['input_sha256'] = hashlib.sha256(raw).hexdigest()
    report['spectra'] = 'unverified' if preview else 'lean-replayed'
    report['scope'] = ('Local linear spectra at the specified fixed equilibrium. Nominal polynomial identities share the spectral check status. Source transcription '
                       'and parameter-to-box bounds are external arithmetic. '
                       'Equal labels do not imply equal dynamics.')
    require(not out.exists(),'choose a new output path')
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        root = Path(tmp)/'evidence'
        inputs = root/'models'
        inputs.mkdir(parents=True)
        (root/'input.json').write_bytes(raw)
        for key,m in models.items():
            data = json.dumps(m,indent=2)
            (inputs/(key+'.json')).write_text(data)
            if preview: (root/(key+'.lean')).write_text(generate(data)[0])
        if preview: (root/'Comparison.lean').write_text('import LeanCAP.Spectral\n'+lemmas)
        else: batch(inputs,root/'verified',comparison=lemmas)
        (root/'report.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
        summary = ['# Model comparison','',report['doi'],'','Spectral checks — '+report['spectra'],'',
                   '| Side | Spectrum | Range |','|---|---|---|']
        for k in ('left','right'):
            r = report[k]
            summary.append(f"| {k} | {r['claim']} | {r.get('robustness',{}).get('claim','Unspecified')} |")
        summary += ['','The local classification '+('changed.' if report['classification_changed'] else 'is unchanged.'),
                    '',report['scope'],'','## Right minus left at nominal values','']
        summary += [f'- {x} evolves with difference `{d}`' for x,d in zip(report['states'],report['nominal_right_minus_left'])]
        summary += ['','## Parameter changes','',json.dumps(report['parameter_changes'],sort_keys=True),
                    '','## Sources','',report['left']['source'],'',report['right']['source']]
        (root/'report.md').write_text('\n'.join(summary)+'\n')
        (root/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+
            p.relative_to(root).as_posix()+'\n' for p in sorted(root.rglob('*')) if p.is_file()))
        root.rename(out)
    return report


def main():
    ap = argparse.ArgumentParser(prog='leancap audit',description=__doc__)
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--preview',action='store_true',help='generate unverified proposals only')
    args = ap.parse_args()
    try: print(json.dumps(audit(args.input,args.output,args.preview),sort_keys=True))
    except (ValueError,TypeError,SyntaxError,OSError,RecursionError) as e: ap.error(str(e))
