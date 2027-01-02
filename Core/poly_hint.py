"""Untrusted forward differentiation of explicit postfix input. Lean checks every entry."""
from fractions import Fraction
import re


def linearize(raw):
    rational=raw.startswith('R ')
    if len(raw)>8192 or not all(re.fullmatch(r'P|R|/|x|c|:|;|\+|\*|-?[0-9]{1,10}',t) for t in raw.split(' ')):
        raise ValueError('Expected single-spaced polynomial tokens')
    header,body = raw.split(' : ')
    tag,d,*coords = header.split(' ')
    n = int(d)
    if tag not in ('P','R') or not (1 if rational else 3)<=n<=10 or len(coords)!=2*n:
        raise ValueError('Supply one exact point of dimension within the admitted range')
    def rat(a,b):
        if int(b)<=0:
            raise ValueError('Positive denominator required')
        return Fraction(int(a),int(b))
    point = [rat(a,b) for a,b in zip(coords[::2],coords[1::2])]
    fields = body.split(' ; ')
    if len(fields)!=n:
        raise ValueError('One equation per state required')
    J = []
    for row in fields:
        stack = []
        tokens = iter(row.split(' '))
        for op in tokens:
            if op=='x':
                i = int(next(tokens,''))-1
                if not 0<=i<n:
                    raise ValueError('State index out of range')
                stack.append((point[i],[Fraction(j==i) for j in range(n)]))
            elif op=='c':
                stack.append((rat(next(tokens,''),next(tokens,'')),[Fraction(0)]*n))
            elif (op in ('+','*') or (rational and op=='/')) and len(stack)>=2:
                y,b = stack.pop()
                x,a = stack.pop()
                if op=='+':
                    stack.append((x+y,[s+t for s,t in zip(a,b)]))
                elif op=='/':
                    if not y: raise ValueError('Undefined original denominator at the supplied point')
                    stack.append((x/y,[(s*y-t*x)/(y*y) for s,t in zip(a,b)]))
                else:
                    stack.append((x*y,[x*t+y*s for s,t in zip(a,b)]))
            else:
                raise ValueError('Invalid postfix expression')
        if len(stack)!=1 or stack[0][0]!=0:
            raise ValueError('Each row must be one expression vanishing at the point')
        J.append(stack[0][1])
    return J


def emit(raw,label):
    J = linearize(raw)
    n = len(J)
    rows = [[str(k) for x in r for k in (x.numerator,x.denominator)] for r in J]
    if label=='stable':
        from lyap_hint import definitions
        hints = definitions(rows,label)
        method = 'Trusted.Lyap.stable jac hint'
    elif label=='growing':
        from growth_hint import definitions
        hints = definitions(rows,label)
        method = 'Trusted.Growth.growing jac growthHint'
    elif label=='neutral':
        from neutral_hint import definitions
        hints = definitions(rows)
        method = 'Trusted.Neutral.neutral jac boundHint forwardHint reverseHint'+' (by decide +kernel)'*5
    else:
        raise ValueError('Unknown claim')
    matrix = '['+','.join('['+','.join(f'({v.numerator} : ℚ)/{v.denominator}' for v in row)+']' for row in J)+']'
    words='['+','.join('['+','.join(map(repr,x))+']' for x in raw.split(' '))+']'
    coords,body=raw.split(' : ')
    points=coords.split()[2:]
    values='['+','.join(f'({a} : ℚ)/{b}' for a,b in zip(points[::2],points[1::2]))+']'
    expr=[]
    for r in body.split(' ; '):
        stack=[]
        ts=iter(r.split())
        for op in ts:
            if op=='x':stack.append(f'(.x {int(next(ts))-1})')
            elif op=='c':stack.append(f'(.c (({next(ts)} : ℚ)/{next(ts)}))')
            else:
                b=stack.pop()
                a=stack.pop()
                if op=='/': b=f'(.inv {b})'
                fn='add' if op=='+' else 'mul'
                stack.append(f'(.{fn} {a} {b})')
        expr.append(stack[0])
    equations='['+','.join(expr)+']'
    lines = ['set_option maxRecDepth 16384','set_option maxHeartbeats 16000000',
        f'def jacRows : Trusted.Tri.Rows := {matrix}',
        f'def jac : Trusted.Tri.Mat {n} := Trusted.Tri.entries jacRows',
        f'def polyWords : List Trusted.Batch.Word := {words}',
        f'def fieldModel : Trusted.Poly.Model {n} := ({values},{equations})',
        'theorem parseProof : Trusted.Poly.parse _ (Trusted.Poly.renderWords polyWords) = some fieldModel := by',
        '  exact Trusted.Poly.parsed polyWords (by decide +kernel) (by decide +kernel) fieldModel (by decide +kernel)',
        *hints,
        f'theorem explicit_model : Trusted.Poly.Certified (Trusted.Poly.renderWords polyWords) .{label} jac := by',
        f'  exact Trusted.Poly.sound _ _ jac fieldModel parseProof (by decide +kernel) (by decide +kernel)',
        f'    ({method} (by decide +kernel))',
        '#print axioms explicit_model',
        '#eval IO.println ("MODEL " ++ Trusted.Poly.renderWords polyWords)',
        '#eval IO.println ("JAC " ++ String.intercalate " ; " ((List.ofFn (fun i => List.ofFn (jac i))).map fun r => String.intercalate " " (r.map fun x => toString x.num ++ " " ++ toString x.den)))']
    if raw.startswith('R '): lines=[s.replace('Trusted.Poly.', 'Trusted.RatField.') for s in lines]
    return '\n'.join(lines)+'\n'
