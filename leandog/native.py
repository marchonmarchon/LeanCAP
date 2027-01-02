"""Native syntax screens. Do not execute the program under review."""
import ast, re, subprocess, math
from fractions import Fraction as Q
from . import ROOT

def encode(t):
    op,*a=t
    if op=='state':return 'x'+a[0]
    if op=='c' and a[1]=='1':return 'c'+a[0]
    if op not in ('+','*','/','^') or len(a)!=2:raise ValueError('native subset requires integer literals and arithmetic')
    return op+' '+' '.join(map(encode,a))

def julia_batch(items):
    if any(len(b)>65536 or not b.isascii() for b in items):raise ValueError('Julia syntax budget or non-ASCII identifier')
    p=subprocess.run(['julia','--startup-file=no','--history-file=no',str(ROOT/'Translator/reader.jl')],
        input=''.join(b.hex()+'\n' for b in items),text=True,capture_output=True,check=True,timeout=30)
    lines=p.stdout.splitlines()
    if len(lines)!=len(items):raise ValueError('Julia parser returned incomplete results')
    return lines

def screening(d):
    lang=d['language']
    src=d.get('source_text','')
    if lang=='sympy':return 'Supplied object only. Earlier domain unknown.'
    if re.search(r'(?i)\b(?:discrete(?:[- ]time)?|next_state|iteration|difference equation)\b',src):
        raise ValueError('Possible discrete map. Resolve dynamics before continuous association.')
    if lang=='python':
        if re.search(r'coding[=:]', '\n'.join(src.splitlines()[:2])):raise ValueError('Remove encoding declarations before review')
        tree=ast.parse(src)
        compile(tree,'<worksheet>','exec')
        if d.get('profile_context'):return 'Forward and reverse body check required. User-declared convention.'
        for n in ast.walk(tree):
            if isinstance(n,ast.FunctionDef) and n.args.args[0].arg not in ('t','time'):
                raise ValueError('Expected time as first Python argument')
        from .backward import reconstruct
        try:
            other,_=reconstruct(src.encode(),d['state_order'],{})
            if other!=[row['tree'] for row in d['equations']]:raise ValueError('Independent Python interpretation differs')
        except (IndexError,KeyError,TypeError,ArithmeticError,RecursionError) as exc:
            raise ValueError('Independent Python reader withheld') from exc
        return 'Independent restricted grammar and Python AST agree' 
    if lang in ('julia','r'):
        if lang=='julia':got=julia_batch([src.encode()])[0]
        else:
            p=subprocess.run(['Rscript','--vanilla','-e',(ROOT/'Translator/reader.R').read_text()],
                input=src,text=True,capture_output=True,timeout=20,check=True)
            got=p.stdout.strip()
        if got=='BLOCK':raise ValueError('Julia operator, statement or literal outside native subset. Check adjacent signs and state assignments.')
        if got!=';'.join(encode(r['tree']) for r in d['equations']):raise ValueError('Native output or scalar tree disagreement')
        return lang+' native ordered trees agree'
    if lang=='matlab':raise ValueError('MATLAB native parser unavailable. Worksheet only.')
    if lang in ('sbml','cellml','latex'):return 'Declarative transcription only'
    raise ValueError('Unsupported source language')

def rounding(t):
    op,*args=t
    if op=='state':return None
    if op=='c':
        q=Q(int(args[0]),int(args[1]))
        if abs(q)>=2**53:raise ValueError('Large constant. Binary64 arithmetic may change the field.')
        return q,float(q)
    values=[rounding(u) for u in args]
    if len(values)!=2 or None in values:return None
    (x,a),(y,b)=values
    if op=='^' and not (0<=y<=24 and y.denominator==1):raise ValueError('Power outside arithmetic screen')
    f={'+':lambda x,y:x+y,'*':lambda x,y:x*y,'/':lambda x,y:x/y,'^':lambda x,y:x**int(y)}[op]
    q,z=f(x,y),f(a,b)
    if q.numerator.bit_length()+q.denominator.bit_length()>8192 or not math.isfinite(z) or z!=float(q) or (q and not z):
        raise ValueError('Constant evaluation differs from directly rounded exact value')
    return q,z

def screen(d):
    issues=[]
    try:status=screening(d)
    except (ValueError,TypeError,OverflowError,SyntaxError,OSError,subprocess.SubprocessError,RecursionError) as exc:
        status='withheld'
        issues.append(str(exc) if isinstance(exc,ValueError) else 'Native reader failed or unavailable for '+d['language'])
    if d['language'] in ('python','julia','r','matlab'):
        try:
            for row in d['equations']:rounding(row['tree'])
        except (ArithmeticError,ValueError,KeyError,RecursionError) as exc:issues.append('Arithmetic screen withheld. '+str(exc))
    return status,issues

def probes(trees,coords):
    """Check for gross local discrepancies. Emulates binary64 on the proposed tree only."""
    def value(t,x):
        op,*a=t
        if op=='state':return x[int(a[0])-1]
        if op=='c':
            q=Q(int(a[0]),int(a[1]))
            return q,float(q)
        q,f=value(a[0],x)
        u,g=value(a[1],x)
        if op=='^' and not (0<=u<=24 and u.denominator==1):raise ValueError('Exponent limit')
        fn={'+':lambda x,y:x+y,'*':lambda x,y:x*y,'/':lambda x,y:x/y,'^':lambda x,y:x**int(y)}[op]
        r,z=fn(q,u),fn(f,g)
        if r.numerator.bit_length()+r.denominator.bit_length()>8192 or not math.isfinite(z):
            raise ValueError('Local arithmetic budget')
        return r,z
    base=list(map(Q,coords))
    # A variable perturbing a nonzero offset can disappear before the
    # offset cancels. A fixed finite displacement alone misses this pattern.
    def cancellation(t):
        op,*a=t
        if op=='state':
            v=base[int(a[0])-1]
            return v,v==0
        if op=='c':return Q(int(a[0]),int(a[1])),False
        u,left=cancellation(a[0])
        v,right=cancellation(a[1])
        if op=='+' and u!=0 and u==-v and (left or right):
            raise ValueError('Opposite nonzero offsets cancel around a zero state. Check runtime rounding.')
        if op=='^' and not (0<=v<=24 and v.denominator==1):raise ValueError('Exponent limit')
        q={'+':lambda:u+v,'*':lambda:u*v,'/':lambda:u/v,'^':lambda:u**int(v)}[op]()
        if q.numerator.bit_length()+q.denominator.bit_length()>8192:raise ValueError('Local arithmetic budget')
        return q,left or right
    for t in trees:cancellation(t)
    for j in range(len(base)):
        for sign in [-1,1]:
            # Off-origin use a larger step to avoid rounding the input itself away.
            p=base.copy()
            p[j]+=Q(sign,2**(60 if not p[j] else 20))
            if float(p[j])==float(base[j]):continue
            for tree in trees:
                exact,approx=value(tree,[(q,float(q)) for q in p])
                if (exact>0)-(exact<0)!=(approx>0)-(approx<0):
                    raise ValueError('Local binary64 sign differs at perturbation of state '+str(j+1))
