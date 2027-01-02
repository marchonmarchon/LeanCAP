import leandog as ld
from leandog.record import Snapshot
def refuse(f,*args):
    try:f(*args)
    except (ValueError,TypeError):return
    raise AssertionError('accepted invalid case')
def run():
    m=b'0 1 0 1 : x c -1 1 * ; y c -2 1 *'
    def read(code,profile='time-first',**kw):
        return ld.worksheet(code.encode(),'python',['x','y'],context=dict(profile=profile,**kw))
    def cmp(w,model=m,label='stable'):
        return ld.compare_model(w,model,label,dynamics='continuous')
    f='def field(t,u,k=2):\n a=-u[0]\n b=-k*u[1]\n return a,b'
    w=read(f)
    assert cmp(w)['comparison']=='structural match'
    assert cmp(read(f.replace('(t,u','(u,t'),'state-first'))['comparison']=='structural match'
    assert cmp(read(f.replace('a,b','b,a')))['comparison']=='mismatch'
    assert cmp(read(f,parameters={'k':1}))['comparison']=='mismatch'
    assert cmp(w,label='growing')['comparison']=='blocked'
    refuse(cmp,Snapshot(dict(w)))
    for bad in ['@other\n'+f,f.replace(' a=', ' dead=1/u[1]\n a='),f.replace(' b=', ' a='),f.replace('a=-u[0]','a=b'),f.replace('t,u','u,t'),f.replace(' a=', ' u[0]='),f.replace('a=-u[0]','a=eval(u)')]:
        refuse(read,bad)
    g='@staticjit\ndef _rhs(x,y,t,k):\n a=-x\n b=-k*y\n return a,b'
    def profile(src):return read(src,'dysts',decorator='staticjit',parameters={'k':2})
    assert cmp(profile(g))['comparison']=='structural match'
    refuse(profile,g.replace('x,y','y,x'))
    refuse(profile,'staticjit=other\n'+g)
    refuse(profile,g.replace('staticjit','other'))
    refuse(read,g,'dysts')
    refuse(lambda: read(g.replace('t,k)', 't,k=2)'), 'dysts',decorator='staticjit'))
    assert cmp(profile(g.replace('t,k)', 't,k=3)')))['comparison']=='structural match'
    assert cmp(read(f.replace('-u[0]','-u[0]+0/u[0]')))['comparison']=='blocked'
    mat=b'M : -1 1 0 1 ; 0 1 -2 1'
    def matrix(src,time='continuous'):return read(src,'matrix',role='open-loop',timebase=time)
    a='A=[[-1,0],[0,-2]]'
    assert cmp(matrix(a),mat)['comparison']=='structural match'
    for time in ['discrete','unknown']:assert cmp(matrix(a,time),mat)['comparison']=='blocked'
    for bad in [a+'\nB=[[0]]',a+'\nD=[[0]]',a+'\nC=[[0]]',a+'\n'+a,a+'\ndt=1',a.replace('-1','k')]:
        refuse(matrix,bad)
    assert cmp(w,mat)['comparison']=='blocked'
    assert cmp(matrix(a),m)['comparison']=='blocked'
    assert ld.inspect_source(b'A=[0 1; -k/m -b/m];','matlab')['missing']==['b','k','m']
    print('Source conventions, reconstruction, negative controls and matrix separation passed')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    run()
