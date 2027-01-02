"""Static importers. Only the validated scalar grammar reaches the algebra engine."""
import ast,re,hashlib
from xml.etree import ElementTree as ET
from math3 import need,Q,model
ID=r'[a-zA-Z][a-zA-Z0-9_]*'
def ident(x):
    need(re.fullmatch(ID,x or ''),'invalid identifier')
    return x

def mathml(e):
    tag=lambda e:e.tag.rsplit('}',1)[-1]
    if tag(e)=='ci':
        need(not len(e),'nested identifier markup unsupported')
        return ident((e.text or '').strip())
    if tag(e)=='cn':
        need(e.get('base','10')=='10' and not len(e) and e.get('type','real') in ('integer','real'),'simple real numbers only')
        return '('+str(Q((e.text or '').strip()))+')'
    need(tag(e)=='apply' and len(e)>1,'unsupported MathML')
    need(not len(e[0]) and not (e[0].text or '').strip(),'nonliteral MathML operator')
    op=tag(e[0]); args=[mathml(x) for x in e[1:]]
    if op in ('exp','ln','sin','cos') and len(args)==1:return ('log' if op=='ln' else op)+'('+args[0]+')'
    if op=='minus' and len(args)==1:return '(-'+args[0]+')'
    ops={'minus':'-','plus':'+','times':'*','divide':'/','power':'^'}
    need(op in ops and (len(args)==2 or op in ('plus','times')),'unsupported MathML '+op)
    return '('+ops[op].join('('+a+')' for a in args)+')'

def xml(src,lang,names):
    need('<!' not in src,'XML declarations other than XML header are disabled')
    root=ET.fromstring(src)
    if lang=='sbml':
        level,ver=root.get('level'),root.get('version')
        need(level=='3' and ver in ('1','2'),'require SBML Level 3 Version 1 or 2')
        ns='http://www.sbml.org/sbml/level3/version'+ver+'/core'
    else:ns='http://www.cellml.org/cellml/2.0#'
    def visit(e,math=False):
        tag=e.tag.split('}')[-1]
        math=math or tag=='math'
        namespace='http://www.w3.org/1998/Math/MathML' if math else ns
        need(e.tag=='{'+namespace+'}'+tag,'namespace mismatch at '+tag)
        need(not (e.tail or '').strip() and (tag in ('ci','cn') or not (e.text or '').strip()),'unexpected XML text at '+tag)
        need(tag not in ('ci','cn') or not len(e),'mixed identifier or number')
        need(all('}' not in a or (lang=='cellml' and tag=='cn' and a=='{'+ns+'}units') for a in e.attrib),'unsupported attribute namespace')
        e.tag=tag
        for item in e:visit(item,math)
    visit(root)
    p={};eq={};loc={}
    def add(key,val,where):
        need(key in names and key not in eq,'duplicate or unexpected state '+key)
        eq[key]=val;loc[key]=where
    if lang=='cellml':
        need(root.tag=='model' and len(root)==1 and root[0].tag=='component','one component, no imports or connections')
        c=root[0];decl={}
        for v in c:
            need(v.tag in ('variable','math'),'unsupported component child')
            if v.tag=='variable':
                k=ident(v.get('name'));need(k not in decl,'duplicate variable');decl[k]=v
        time=set()
        for i,e in enumerate(c.findall('math/*')):
            need(e.tag=='apply' and len(e)==3 and e[0].tag=='eq','expected equality')
            d=e[1]
            need(d.tag=='apply' and len(d)==3 and d[0].tag=='diff' and d[1].tag=='bvar' and len(d[1])==1 and d[2].tag=='ci','first derivatives only')
            need(d[1][0].tag=='ci','expected independent variable identifier')
            time.add(ident((d[1][0].text or '').strip()))
            add(d[2].text.strip(),mathml(e[2]),'component/math/equation '+str(i+1))
        need(len(time)==1 and not time.intersection(names) and time.union(names)<=set(decl),'state/time declaration mismatch')
        # Check the original tree even when cancellation would erase time.
        refs={ident((z.text or '').strip()) for e in c.findall('math/*') for z in e[2].iter('ci')}
        need(not refs.intersection(time),'nonautonomous CellML, time occurs in the field')
        need(refs<=set(decl),'undeclared CellML variable')
        for k,v in decl.items():
            if k not in names and k not in time:p[k]=str(Q(v.get('initial_value')))
    else:
        need(root.tag=='sbml' and len(root)==1 and root[0].tag=='model','expected SBML model')
        m=root[0]
        need(not any(k.endswith('required') and v in ('true','1') for k,v in root.attrib.items()),'SBML extension required')
        allowed='model listOfCompartments compartment listOfSpecies species listOfParameters parameter listOfRules rateRule listOfReactions reaction listOfReactants listOfProducts speciesReference listOfModifiers modifierSpeciesReference kineticLaw math'.split()
        def check(e):
            need(e.tag in allowed,'unsupported SBML element '+e.tag)
            need('conversionFactor' not in e.attrib,'conversion factors unsupported')
            if e.tag!='math':
                for v in e:check(v)
        check(m)
        comps=m.findall('listOfCompartments/compartment')
        need(len(comps)==1 and comps[0].get('constant')=='true' and Q(comps[0].get('size'))==1,'one constant unit compartment required')
        comp=ident(comps[0].get('id'));p[comp]='1'
        species=m.findall('listOfSpecies/species')
        need(sorted(ident(e.get('id')) for e in species)==sorted(names),'species list does not match states')
        for e in species:
            need(e.get('compartment')==comp and e.get('boundaryCondition','false')=='false' and e.get('constant','false')=='false','dynamic species only')
        for el in m.findall('listOfParameters/parameter'):
            k=ident(el.get('id'));need(k not in p and el.get('constant','true')=='true','constant unique parameters only')
            p[k]=str(Q(el.get('value')))
        rules=m.findall('listOfRules/rateRule'); rx=m.findall('listOfReactions/reaction')
        need(bool(rules)!=bool(rx),'choose rate rules or reactions')
        for el in rules:
            a=el.findall('math/*');need(len(a)==1,'one rate expression')
            add(el.get('variable'),mathml(a[0]),'rateRule/'+el.get('variable'))
        if rx:
            eq={k:'0' for k in names};loc={k:[] for k in names}
            for i,r in enumerate(rx):
                a=r.findall('kineticLaw/math/*');need(len(a)==1,'one kinetic law')
                need(r.findall('listOfReactants/speciesReference') or r.findall('listOfProducts/speciesReference'),'missing reaction participants')
                v=mathml(a[0])
                for side,sign in [('Reactants','-'),('Products','+')]:
                    for ref in r.findall('listOf'+side+'/speciesReference'):
                        k=ref.get('species');weight=Q(ref.get('stoichiometry','1'))
                        need(k in eq and weight>0 and ref.get('constant','true')=='true','constant stoichiometry required')
                        eq[k]+=sign+'('+str(weight)+')*('+v+')'
                        loc[k].append('reaction/'+r.get('id',str(i+1)))
    return p,eq,loc

def latex(v):
    from binding5 import check_tex_rhs
    check_tex_rhs(v)
    need(not re.search(r'\\left(?!\s*\()|\\right(?!\s*\))|\\(?:times|cdot)[A-Za-z]',v),
         'use explicit TeX commands with visible delimiters')
    need(v.count(r'\left')==v.count(r'\right'),'unpaired TeX delimiters')
    v=v.replace('\\cdot','*').replace('\\times','*').replace('\\left','').replace('\\right','')
    while True:
        w=re.sub(r'\\frac\{([^{}]+)\}\{([^{}]+)\}',r'((\1)/(\2))',v)
        if w==v:break
        v=w
    v=re.sub(r'\^\{([^{}]+)\}',r'^(\1)',v)
    need('{' not in v and '}' not in v,'unresolved TeX grouping, use visible parentheses')
    return v

def postfix(row,names):
    # Keep the original tokens. Lean independently parses the identical sequence.
    a=row.split()
    need(0<len(a)<=120,'postfix row length')
    stack=[];pos=0
    def num(signed=False):
        nonlocal pos
        need(pos<len(a) and re.fullmatch(r'-?[0-9]+' if signed else r'[0-9]+',a[pos]) and len(a[pos])<=100,'invalid integer')
        pos+=1
        return int(a[pos-1])
    while pos<len(a):
        op=a[pos];pos+=1
        if op=='x':
            i=num();need(i<len(names),'index out of range')
            stack.append(names[i])
        elif op=='c':
            n=num(True);d=num();need(d>0,'zero divisor')
            stack.append(f'({n}/{d})')
        elif op in ('+','*'):
            need(len(stack)>=2,'postfix underflow')
            b=stack.pop();stack[-1]='('+stack[-1]+op+b+')'
        elif op=='^':
            n=num();need(stack and n<=24,'unsupported power')
            stack[-1]='('+stack[-1]+'^'+str(n)+')'
        else:raise ValueError('unknown postfix token')
    need(len(stack)==1,'postfix stack imbalance')
    return stack[0]

def power_groups(text):
    # MATLAB and Python group repeated powers differently. Reject ungrouped
    # chains, including dotted powers and chains separated by unary signs.
    levels=[False];prev=''
    for token in re.findall(r'\*\*|[()^*/,+-]|[a-zA-Z0-9_.]+',text):
        if token=='(':levels.append(False)
        elif token==')':
            need(len(levels)>1,'unmatched parenthesis')
            levels.pop()
        elif token in ('^','**'):
            need(token=='^' and not levels[-1],'parenthesize each MATLAB power explicitly')
            levels[-1]=True
        elif token in ('*','/',','):levels[-1]=False
        elif token in ('+','-') and prev!='^' and prev not in ('+','-'):levels[-1]=False
        prev=token
    need(len(levels)==1,'unmatched parenthesis')

def source(spec,names):
    lang=spec['language'].lower();raw=spec['text'];p={};eq={};loc={}
    need(set(spec)<=set('language text locator parameters'.split()) and type(raw)==str and 0<len(raw)<=150000,'bad source')
    need(lang in ('exact','python','matlab','r','julia','latex','sbml','cellml','postfix'),'unsupported language')
    from binding5 import check_math_names,check_source
    from program7 import LANGUAGES,parse
    output_contract=None
    if lang not in LANGUAGES and lang not in ('sbml','cellml'):check_source(raw,lang)
    param_lines={};structured=None
    if lang in LANGUAGES:
        program=parse(lang,raw,names)
        eq,loc,p,param_lines,binding,output_contract=program.bind(names,spec.get('parameters',{}))
    elif lang=='postfix':
        need(not spec.get('parameters') and len(raw.splitlines())==len(names),'use one parameter-free postfix row per state')
        for i,(k,row) in enumerate(zip(names,raw.splitlines())):
            eq[k]=postfix(row,names);loc[k]='line '+str(i+1)
    elif lang in ('sbml','cellml'):
        need(not spec.get('parameters'),'structured models must declare parameters internally')
        p,eq,loc=xml(raw,lang,names)
        root=ET.fromstring(raw)
        structured=dict(format=root.tag,attributes=root.attrib,validation='native validation unavailable, association blocked',
            declarations=[dict(tag=e.tag,attributes=e.attrib) for e in root.iter() if e.tag.split('}')[-1] in ('variable','species','compartment','parameter','model')])
    else:
        def seteq(k,v,i):
            need(k in names and k not in eq,'duplicate or unknown derivative at '+str(i))
            eq[k]=v;loc[k]='line '+str(i)
        if lang in ('exact','latex'):
            for i,line in enumerate(raw.splitlines(),1):
                line=line.split('%' if lang in ('latex','matlab') else '#')[0].strip().rstrip(';')
                if not line:continue
                if lang=='latex':
                    line=re.sub(r'\\[,;:!]|\\(?:qquad|quad|thinspace)\b',' ',line)
                    need(not re.search(r'\^\s*[0-9]{2}',line),'brace multi-digit TeX exponents')
                    line=line.replace(r'\[','').replace(r'\]','').strip('$').replace('&',' ').rstrip('\\')
                    from binding5 import tex_assignment
                    need(not re.search(r'\^\s*[-+]|\^\s*(?:\d|\{[^{}]+\})\s*\^',line),'use a single braced exponent or explicit grouping')
                    need(not re.match(r'd\w+\s*=',line),'use explicit derivative notation')
                    need(not re.search(r'\^\s*(?!\s)(?!\{|[0-9](?![.0-9]))',line),'brace signed or compound TeX exponents')
                    line=tex_assignment(line)
                    line=latex(line)
                a=re.fullmatch(r'(\w+)\s*=\s*(.+)',line)
                need(a,'one scalar assignment per line at '+str(i))
                k,v=a.groups()
                if k.startswith('d') and k[1:] in names:seteq(k[1:],v,i)
                else:
                    need(k not in names and k not in p,'ambiguous binding')
                    p[ident(k)]=str(Q(v));param_lines[k]=i
    for k,v in ({} if lang in LANGUAGES else spec.get('parameters',{})).items():
        need(k not in p,'parameter already assigned');p[k]=str(Q(v))
    need(not set(names+list(p)).intersection(('exp','sin','cos','log')),'reserved function name')
    need(set(eq)==set(names),'incomplete derivatives')
    if lang not in LANGUAGES:
        binding=check_math_names(eq,names,p) if lang in ('exact','latex') else 'structured'
    if lang=='latex':
        for word in names+list(p):
            need(len(word)==1,'use single-letter TeX variables and explicit products')
        for expr in eq.values():power_groups(expr)
    case=dict(schema='leandog.math/3',states=names,parameters=p,rhs=[eq[k] for k in names])
    xs,fs,g=model(case)
    program=lang in ('python','matlab','julia','r')
    risks=[]
    if program:
        if '/' in raw or any('/' in v for v in p.values()):risks.append('division')
        if re.search(r'\d+\.\d+|\d+[eE][+-]?\d+',raw) or any('.' in str(v) for v in spec.get('parameters',{}).values()):risks.append('decimal')
        if re.search(r'\d{7,}',raw) or any(re.search(r'\d{7,}',v) for v in p.values()):risks.append('large coefficient')
        if re.search(r'\^|\*\*',raw):risks.append('power')
        # Restrict implicit exact comparisons to simple affine scalar code.
        # Every product must be a small integer times a state, never a chain.
        for rhs in eq.values():
            tree=ast.parse(rhs.strip().replace('^','**'),mode='eval')
            for node in ast.walk(tree):
                if isinstance(node,ast.Call):
                    risks.append('function evaluation')
                if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Mult):
                    operands=(node.left,node.right)
                    def small(v):
                        if isinstance(v,ast.UnaryOp):v=v.operand
                        return isinstance(v,ast.Constant) and type(v.value)==int and abs(v.value)<1000000
                    if not any(isinstance(v,ast.Name) and v.id in names and small(w)
                               for v,w in (operands,operands[::-1])):
                        risks.append('compound product')
        risks=sorted(set(risks))
        if lang=='julia' and re.search(r'\d+\s*\*\s*[-+]?\d+',raw):risks.append('integer product')
        if not risks:
            from binding5 import cancellation
            if cancellation(eq.values(),names,p):risks.append('binary64 cancellation or unsupported probe')
            # A diagonal probe cannot rule out cancellation on other directions.
            from binding5 import has_offset
            if any(has_offset(expr,names) for expr in eq.values()):risks.append('additive offset')
            risks=sorted(set(risks))
    return dict(structured=structured,language=lang,binding=binding,output_contract=output_contract,parameter_lines=param_lines,program=program,runtime_risks=risks,runtime_verified=False,arithmetic='Exact real expressions. Runtime floating-point behavior has not been certified.',
                decimal_program=lang in ('python','matlab','julia','r') and bool(re.search(r'\d+\.\d+|\d+[eE][+-]?\d+',raw)),**({'source_tokens':[row.split() for row in raw.splitlines()]} if lang=='postfix' else {}),locator=spec.get('locator',''),sha256=hashlib.sha256(raw.encode()).hexdigest(),
                lines=loc,model=case,canonical=list(map(str,fs)),nonzero=list(map(str,g))),xs,fs,g

