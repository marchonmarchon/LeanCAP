from unittest.mock import patch
import leandog as l
from leandog.backward import reconstruct
from leandog.intake import structure

def run():
    src=b'def f(t,u,k=2,j=2):\n    a=-k*u[0]\n    return a,-j*u[1]'
    names=['x','y'];ctx={'profile':'time-first'}
    def read(raw=src,context=ctx):
        return l.worksheet(raw,'python',names,context=context)
    def refuse(*a):
        try:read(*a)
        except ValueError:return
        raise AssertionError(a)
    with patch('ast.parse',side_effect=AssertionError):
        trees,shape=reconstruct(src,names,ctx)
    assert [e['tree'] for e in read()['equations']]==trees
    swapped=src.replace(b'-k',b'-j')
    assert reconstruct(swapped,names,ctx)[0]==trees
    with patch('leandog.intake.reconstruct',return_value=reconstruct(swapped,names,ctx)):refuse(src)
    with patch('leandog.intake.reconstruct',return_value=(trees[::-1],shape)):refuse(src)
    with patch('leandog.backward.matrices',return_value={}):
        refuse(b'A=[[-1,0],[0,-2]]',dict(profile='matrix',timebase='continuous',role='open-loop'))
    both=src+b'\n'+src.replace(b'def f',b'def g').replace(b'-k',b'k')
    refuse(both)
    assert read(both,dict(ctx,function='g'))['function']=='g'
    refuse(both+b'\nf=g',dict(ctx,function='g'))
    refuse(src,dict(ctx,function='g'))
    method=b'from dysts.base import staticjit\nclass Sim:\n    @staticjit\n    def _rhs(x,y,t):\n        return -x,-y'
    c=dict(profile='dysts',function='Sim._rhs',decorator='staticjit')
    assert read(method,c)['decorator_origin']=='static import only'
    refuse(method.replace(b'dysts',b'other'),c)
    one=l.bind_parameters(ctx,b'{"k":2}')
    assert read(src,one)['revision']!=read(src,l.bind_parameters(ctx,b'{"k": 2}'))['revision']
    refuse(src,l.bind_parameters(ctx,b'{"k":2,"k":3}'))
    refuse(src,dict(one,parameters={'k':3}))
    u={'time':'s','states':{'x':'m','y':'m'}}
    p=['0','0']
    w=read(src,dict(ctx,point=p,units=u,locator='A'))
    t=dict(point=p,states=names,parameters={'k':'2','j':'2'},units=u,locator='A')
    def compare(target):return l.compare_model(w,b'0 1 0 1 : x c -2 1 * ; y c -2 1 *','stable',target=target,dynamics='continuous')['comparison']
    assert compare(t)=='structural match'
    for bad in [dict(t,locator='B'),dict(t,units=dict(u,time='ms')),dict(t,point=['1','0'])]:assert compare(bad)=='blocked'
    print('Independent parsing, injected disagreements, modules, snapshots, point, locator and unit tests passed')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    run()
