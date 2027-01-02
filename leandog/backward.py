"""Restricted independent reader. No Python parser, tokenizer or source execution."""
import re
from fractions import Fraction as F

LEX=re.compile(r'\*\*|[A-Za-z_]\w*|\d+\.?\d*|\.\d+|[][().,@=:+*/-]')
ID=re.compile(r'[A-Za-z_]\w*')
def check(ok,msg='Independent reader rejected syntax'):
    if not ok:raise ValueError(msg)

def lines(raw):
    stack=[];tokens=[];count=0
    for n,row in enumerate(raw.decode('ascii').replace('\r\n','\n').split('\n'),1):
        row=row.partition('#')[0].rstrip(' ')
        if not row:continue
        pos=len(row)-len(row.lstrip(' '))
        if not stack:indent=pos;start=n
        while pos<len(row):
            if row[pos]==' ':pos+=1;continue
            m=LEX.match(row,pos)
            check(m,f'Unsupported token on line {n}')
            t=m[0];pos=m.end();count+=1
            check(count<=16000 and len(stack)<80,'Syntax budget')
            if t in ('(','['):stack.append(t)
            if t in (')',']'):check(stack and stack.pop()=={')':'(',']':'['}[t])
            tokens.append(t)
        if not stack:
            yield indent,start,tokens
            tokens=[]
    check(not stack)

class Reader:
    def __init__(self,ts):
        self.ts=ts;self.i=0
    def peek(self):return self.ts[self.i] if self.i<len(self.ts) else ''
    def take(self,t=None):
        v=self.peek();check(v and (t is None or t==v))
        self.i+=1
        return v
    def eat(self,t):
        if self.peek()!=t:return False
        self.take();return True
    def name(self):
        v=self.take();check(ID.fullmatch(v));return v
    def end(self):check(not self.peek(),'Unconsumed source tokens')
    def seq(self,close=''):
        a=[]
        while self.peek()!=close:
            a.append(self.expr())
            if not self.eat(','):break
        if close:self.take(close)
        return a
    def expr(self,minimum=0):
        t=self.take()
        if t in ('+','-'):x=('u'+t,self.expr(25))
        elif t=='(':
            x=self.expr()
            if self.eat(','):x=('array',[x]+self.seq(')'))
            else:self.take(')')
        elif t=='[':x=('array',self.seq(']'))
        elif ID.fullmatch(t):
            x=('name',t)
            if self.eat('['):
                i=self.take();check(i.isdigit());self.take(']');x=('index',t,int(i))
        else:
            check(len(t)<=64 and re.fullmatch(r'(?:\d+\.?\d*|\.\d+)',t))
            x=('c',str(F(t)))
        prec={'+':10,'-':10,'*':20,'/':20,'**':30}
        while prec.get(self.peek(),-1)>=minimum:
            op=self.take()
            x=(op,x,self.expr(prec[op]+int(op!='**')))
        return x

def scalar(x):
    if x[0]=='array':return [scalar(q) for q in x[1]]
    if x[0] in ('u-','u+'):return str(F(scalar(x[1]))*(-1 if x[0]=='u-' else 1))
    check(x[0]=='c');return x[1]

def matrices(raw):
    out={}
    for indent,n,ts in lines(raw):
        check(indent==0)
        r=Reader(ts);k=r.name();r.take('=')
        if r.peek()!='[':
            f=r.name()
            if f=='np':r.take('.');f+='.'+r.name()
            check(f in ('np.array','Matrix','array'));r.take('(')
            x=r.expr();r.take(')')
        else:x=r.expr()
        r.end();check(k[0].upper() not in out)
        out[k[0].upper()]=scalar(x)
    return out

def reconstruct(raw,states,ctx):
    rows=list(lines(raw));check(rows)
    n=len(states);args=[];defaults={};inputs={};bins={};defs={};used=set()
    state=lambda i:['state',str(i+1)]
    def num(x):
        q=F(x);return ['c',str(q.numerator),str(q.denominator)]
    def value(v):return list(map(num,v)) if type(v)==list else num(v)
    base=0;cls='';imp=False;decor='';header=''
    if rows[0][2]==['from','dysts','.','base','import','staticjit']:
        check(rows.pop(0)[0]==0);imp=True
    starts=[i for i,(depth,_,ts) in enumerate(rows) if depth==0 and ts[0] in ('class','def')]
    if len(starts)>1:
        blocks={};first=0
        for j,i in enumerate(starts):
            name=rows[i][2][1]
            check(name not in blocks and name not in ('staticmethod','staticjit'))
            end=starts[j+1] if j+1<len(starts) else len(rows)
            while end>i and rows[end-1][0]==0 and rows[end-1][2][0]=='@':end-=1
            check(i==first or (i==first+1 and rows[first][2] in (['@','staticmethod'],['@','staticjit'])))
            check(all(a>0 for a,_,_ in rows[i+1:end]))
            blocks[name]=rows[first:end];first=end
        check(first==len(rows))
        rows=blocks[ctx['function'].split('.')[0]]
    if rows[0][2][0]=='class':
        off,_,ts=rows.pop(0);check(off==0 and len(ts)==3 and ts[-1]==':')
        cls=ts[1]+'.';base=rows[0][0];check(base>0)
    if rows[0][2][0]=='@':
        off,_,ts=rows.pop(0);check(off==base and len(ts)==2)
        decor=ts[1];check(decor in ('staticjit','staticmethod') and ctx.get('decorator')==decor)
    check(not cls or decor)
    check(not imp or decor=='staticjit')
    isfun=rows[0][2][0]=='def'
    if isfun:
        off,_,ts=rows.pop(0);check(off==base)
        r=Reader(ts);r.take('def');header=cls+r.name();r.take('(')
        check(ctx.get('function',header)==header,'Selected name differs')
        while not r.eat(')'):
            k=r.name();check(k not in args);args.append(k)
            if r.eat('='):defaults[k]=scalar(r.expr())
            if not r.eat(','):r.take(')');break
        r.take(':');r.end()
        check(rows and rows[0][0]>base)
        if ctx.get('profile')=='dysts':
            cut=n+1
            check(header.split('.')[-1]=='_rhs' and args[:cut]==list(states)+['t'])
            check(sorted(ctx.get('parameters',{}))==args[cut:])
            inputs.update((k,state(i)) for i,k in enumerate(states))
        else:
            cut=2;ti=int(ctx.get('profile')=='state-first')
            check(args[ti] in ('t','time'))
            bins[args[1-ti]]=[state(i) for i in range(n)]
        for k in args[cut:]:
            v=ctx.get('parameters',{}).get(k,defaults.get(k))
            check(v is not None,'Unconfirmed argument')
            (bins if type(v)==list else inputs)[k]=value(v)
    else:
        check(not ctx and rows[0][0]==0)
        inputs.update((k,state(i)) for i,k in enumerate(states))
    shape=[];out=None;indent=rows[0][0]
    for off,line,ts in rows:
        check(off==indent and out is None,f'Unexpected statement at line {line}')
        r=Reader(ts)
        if r.eat('return'):
            check(isfun);out=r.seq()
            if len(out)==1 and out[0][0]=='array':out=out[0][1]
        else:
            dest=r.seq('=');check(dest,'Missing assignment target');val=r.expr()
            if len(dest)==1 and dest[0][0]=='array':dest=dest[0][1]
            check(all(t[0]=='name' for t in dest))
            keys=[q[1] for q in dest]
            check(not set(keys).intersection(args+list(defs)+list(inputs)))
            shape.append((keys,val))
            if len(keys)>1 or (keys==list(states) and val[0]=='name' and val[1] in bins):
                check(keys==list(states) and val[0]=='name')
                inputs.update(zip(keys,bins[val[1]],strict=True))
            else:defs[keys[0]]=val
        r.end()
    if not isfun:
        out=[('name','d'+k) for k in states]
    check(out and len(out)==n)
    budget=12000
    def neg(x):return num(-F(int(x[1]),int(x[2]))) if x[0]=='c' else ['*',x,num(-1)]
    def visit(t):
        nonlocal budget
        budget-=1;check(budget>0,'Reverse expansion budget')
        op,k,*rest=t
        if op=='name':
            if k in inputs:return inputs[k]
            check(k in defs,'Unbound name '+k)
            used.add(k);return visit(defs[k])
        if op=='index':return bins[k][rest[0]]
        if op=='c':return num(k)
        x=visit(k)
        if op=='u-':return neg(x)
        if op=='u+':return x
        y=visit(rest[0])
        if op=='-':return ['+',x,neg(y)]
        return ['^' if op=='**' else op,x,y]
    trees=[visit(q) for q in out]
    check(used==set(defs),'Unused computation may contain a domain restriction')
    return trees,(header,decor,args,defaults,shape,out)
