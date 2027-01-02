"""Numeric export reader. MATLAB recognition gives diagnostics only."""
import ast,re
from fractions import Fraction as F
from .record import digest,wire,_capture
def dependencies(s):
    # Report external symbols, never infer whitespace or matrix dimensions in MATLAB.
    s=re.sub(r'%[^\n]*','',s)
    return sorted(set(re.findall(r'\b[A-Za-z]\w*',s))-set(re.findall(r'(?m)^\s*([A-Za-z]\w*)\s*=',s)))
def matrix_capture(src,names,ctx,meta):
    if meta['kind']!='matrix' or set(ctx)-{'profile','role','timebase','locator','point','units'}:raise ValueError('Expected only numeric matrix assignments and role/timebase declarations')
    matrices={};locations={};blocks=[]
    if ctx.get('role') not in ('open-loop','closed-loop','linearization'):blocks.append('Specify matrix role')
    if ctx.get('timebase')!='continuous':blocks.append('Declare continuous time. Discrete or unknown timebase withheld.')
    tree=ast.parse(src);compile(tree,'<matrix>','exec')
    def entry(x):
        token=ast.get_source_segment(src,x)
        if len(token)>64 or not re.fullmatch(r'[+-]?(?:\d+(?:\.\d*)?|\.\d+)',token):raise ValueError('Use signed decimal entries without arithmetic or omitted values')
        q=F(token)
        if abs(q)>=2**53:raise ValueError('Large numeric entry may round')
        return str(q)
    for st in tree.body:
        if type(st)!=ast.Assign or len(st.targets)!=1 or type(st.targets[0])!=ast.Name:raise ValueError('Supply isolated matrix assignments')
        name=st.targets[0].id
        name=name.upper()
        if not re.fullmatch('[ABCD][0-9]*',name) or name[0] in matrices:raise ValueError('Ambiguous matrix name or duplicate assignment')
        if matrices and name[1:]!=suffix:raise ValueError('Matrix identifiers must share a suffix')
        suffix=name[1:];v=st.value
        if isinstance(v,ast.Call):
            if ast.unparse(v.func) not in ('np.array','array','Matrix') or v.keywords or len(v.args)!=1:raise ValueError('Unsupported matrix constructor or conversion')
            v=v.args[0]
        if type(v)!=ast.List or not 1<=len(v.elts)<=10 or not all(type(r)==ast.List and 1<=len(r.elts)<=10 for r in v.elts):raise ValueError('Use rectangular numeric rows, dimensions 1–10')
        m=[[entry(q) for q in row.elts] for row in v.elts]
        if len(set(map(len,m)))!=1:raise ValueError('Ragged matrix')
        # Second reading checks Python numeric layout and signs separately.
        actual=ast.literal_eval(v)
        if [[float(F(q)) for q in row] for row in m]!=actual:raise ValueError('Numeric replay differs')
        matrices[name[0]]=m;locations[name]=[row.lineno for row in v.elts]
    n=len(names)
    if 'A' not in matrices or len(matrices['A'])!=n or len(matrices['A'][0])!=n:raise ValueError('A must be square in declared order')
    if 'B' in matrices and len(matrices['B'])!=n:raise ValueError('B row count')
    if 'C' in matrices and len(matrices['C'][0])!=n:raise ValueError('C column count')
    if 'D' in matrices and ('B' not in matrices or 'C' not in matrices or len(matrices['D'])!=len(matrices['C']) or len(matrices['D'][0])!=len(matrices['B'][0])):raise ValueError('D requires compatible B and C')
    from .backward import matrices as independent
    if independent(src.encode())!=matrices:raise ValueError('Independent matrix disagreement')
    if ctx.get('role')=='linearization' and 'point' not in ctx:blocks.append('Specify the operating point')
    if re.search(r'(?i)\b(discrete|sampled|iteration|difference equation|next_state)\b',src):blocks.append('Resolve discrete-time evidence')
    data=dict(language='python',reader_version='3.0.0rc1',schema='leandog.untrusted-proposal/2',review='required',source_kind='matrix',
        source_text=src,source_sha256=digest(src.encode()),profile_context=ctx,matrices=matrices,state_order=names,
        locations=locations,reader_blocks=blocks,syntax_check='Numeric export only. Constructors, feedback and runtime unverified.',
        equations=[],parameters={},translation_verified=False,runtime_verified=False,paper_verified=False)
    data['revision']=digest(wire(data))
    return _capture(data)
