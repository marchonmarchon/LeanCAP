from pathlib import Path
import sys,json,hashlib,inspect,tempfile
import leandog as ld
from launch3 import action
def rejects(f):
    try:f()
    except (ValueError,TypeError,FileExistsError,UnicodeError):return
    raise AssertionError('Expected withheld result')
root=Path(__file__).resolve().parent
def run():
    m=json.loads((root/'admission.json').read_bytes())
    assert m['version']==ld.__version__=='3.0.0rc1'
    assert m['default']=='withheld' and len(m['legacy'])==59
    assert list(m['admitted'])==['planar-polynomial-spectrum','exact-matrix-spectrum','triangular-matrix-spectrum','lyapunov-matrix-stability','exact-matrix-growth','exact-matrix-neutral','polynomial-linearization','rational-linearization', 'interval-enclosure', 'root-isolation']
    gate=m['admitted']['planar-polynomial-spectrum']
    assert gate['core']==ld.SPEC==hashlib.sha256((root/'Core/Trusted.lean').read_bytes()).hexdigest()
    matrix=m['admitted']['exact-matrix-spectrum']
    ext=(root/'Core/MatrixCore.lean').read_bytes()
    assert hashlib.sha256(ext).hexdigest()==matrix['extension']
    assert hashlib.sha256((root/'Core/Trusted.lean').read_bytes()+b'\n'+ext.split(b'\n',1)[1]).hexdigest()==matrix['core']==ld.MATRIX_SPEC
    tri=m['admitted']['triangular-matrix-spectrum']
    extension=(root/'Core/Triangular.lean').read_bytes()
    assert hashlib.sha256(extension).hexdigest()==tri['extension']
    _,extra,body=extension.split(b'\n',2)
    batch=(root/'Core/Batch.lean').read_bytes()
    assert hashlib.sha256(batch).hexdigest()==tri['batch']
    assert hashlib.sha256(extra+b'\n'+(root/'Core/Trusted.lean').read_bytes()+b'\n'+body+b'\n'+batch.split(b'\n',1)[1]).hexdigest()==tri['core']==ld.TRI_SPEC
    ly=m['admitted']['lyapunov-matrix-stability']
    lyext=(root/'Core/Lyapunov.lean').read_bytes()
    assert hashlib.sha256(lyext).hexdigest()==ly['extension']
    _,imp,lybody=lyext.split(b'\n',2)
    prefix=extra+b'\n'+(root/'Core/Trusted.lean').read_bytes()+b'\n'+body+b'\n'+batch.split(b'\n',1)[1]
    assert hashlib.sha256(imp+b'\n'+prefix+b'\n'+lybody).hexdigest()==ly['core']==ld.LYAP_SPEC
    from Core.verify import statement as select
    assert 'Trusted.Tri.Certified' in select((root/'Core/examples/triangular.ld').read_bytes(),'stable')[1]
    sample=(root/'Core/examples/lyapunov.ld').read_bytes()
    assert 'Trusted.Lyap.Certified' in select(sample,'stable')[1]
    rejects(lambda:select(sample,'neutral'))
    rejects(lambda:select(sample.replace(b'-40',b'40'),'stable'))
    grow=m['admitted']['exact-matrix-growth']
    g=(root/'Core/Growth.lean').read_bytes()
    assert hashlib.sha256(g).hexdigest()==grow['extension']
    assert hashlib.sha256(imp+b'\n'+prefix+b'\n'+lybody+b'\n'+g.split(b'\n',1)[1]).hexdigest()==grow['core']==ld.GROWTH_SPEC
    pos=(root/'Core/examples/growth.ld').read_bytes()
    assert 'Trusted.Growth.Certified' in select(pos,'growing')[1]
    rejects(lambda:select(sample,'growing'))
    rejects(lambda:select(pos,'stable'))
    combined=imp+b'\n'+prefix+b'\n'+lybody+b'\n'+g.split(b'\n',1)[1]
    for name,key,pin in [('Neutral','exact-matrix-neutral',ld.NEUTRAL_SPEC),('Polynomial','polynomial-linearization',ld.POLY_SPEC)]:
        ext=(root/'Core'/(name+'.lean')).read_bytes()
        gate=m['admitted'][key]
        assert hashlib.sha256(ext).hexdigest()==gate['extension']
        combined+=b'\n'+ext.split(b'\n',1)[1]
        assert hashlib.sha256(combined).hexdigest()==gate['core']==pin
    for name,key,pin in [('Rational','rational-linearization',ld.RATIONAL_SPEC),('Enclosure','interval-enclosure',ld.ENCLOSURE_SPEC),('Isolation','root-isolation',ld.ISOLATION_SPEC)]:
        ext=(root/'Core'/(name+'.lean')).read_bytes()
        gate=m['admitted'][key]
        assert hashlib.sha256(ext).hexdigest()==gate['extension']
        if name=='Rational':
            _,imp,body=ext.split(b'\n',2)
            combined=imp+b'\n'+combined+b'\n'+body
        else: combined+=b'\n'+ext.split(b'\n',1)[1]
        assert hashlib.sha256(combined).hexdigest()==gate['core']==pin
    for name,label in [('rational','stable'),('roots','isolated'),('interval','enclosed')]:
        assert 'theorem explicit_model' in select((root/f'Core/examples/{name}.ld').read_bytes(),label)[1]
    for bad in (b'R 1 0 1 : x 1 x 1 / c -1 1 +',b'R 1 0 1 : c 0 1 c 1 1 x 1 / *'):
        rejects(lambda:select(bad,'stable'))
    for label in ('enclosed','isolated'):
        rejects(lambda:select(b'I 1 -1 1 1 1 : x 1 x 1 /',label))
    assert "sameZeros" in select((root/"Core/examples/expanded.ld").read_bytes(),"isolated")[1]
    poly=(root/'Core/examples/poly.ld').read_bytes()
    assert 'Trusted.Poly.Certified' in select(poly,'neutral')[1]
    rejects(lambda:select(poly.replace(b'x 1',b'x 0',1),'neutral'))
    rejects(lambda:select(poly.replace(b'1 2',b'1 3',1),'neutral'))
    assert 'Trusted.Neutral.Certified' in select((root/'Core/examples/axis.ld').read_bytes(),'neutral')[1]
    for key,v in m['legacy'].items():
        assert v['status']=='withheld' and v['missing']
        data=dict(schema=key,approved=True,accepted=True)
        rejects(lambda:ld.analyze(data))
        rejects(lambda:action(dict(op='verify',model=data,label='stable',approval=True)))
    sys.path.insert(0,str(root/'Core'))
    from verify import statement
    for bad in [b'',b'x\r',b'x\n',b'x  y',b'0\t1',b'x\x00',b'\xc3\xa9',b'{}',b'\xef\xbb\xbf0',b'1'*11,b'x '*128+b'x']:
        rejects(lambda:statement(bad,'stable'))
    class Derived(str):pass
    model=(root/'Core/examples/complete.ld').read_bytes()
    for label in [Derived('stable'),'stable ','unknown',True,None,1]:
        rejects(lambda:statement(model,label))
    rejects(lambda:statement(bytearray(model),'stable'))
    with tempfile.TemporaryDirectory() as d:
        rejects(lambda:ld.verify_model(model,'stable',d))
    for src in [b'function f(du,u,p,t)\n# note\rdu[1]=-u[1]\nend',b'function f(du,u,p,t)\ndu[1]=-u[1]\r#note\nend']:
        rejects(lambda:ld.worksheet(src,'julia',['x']))
    rejects(lambda:ld.worksheet(b'function dydt=rhs(t,y)\ndydt=[-y (1)];\nend','matlab',['x']))
    import sympy as sp
    x,y,a=sp.symbols('x y a',real=True)
    sheet=ld.sympy_worksheet([-a*x,-y],[x,y],[0,0],parameters={a:2})
    assert sheet['review']=='required' and 'label' not in sheet
    rejects(lambda:ld.certify_stability([-x,-y],[x,y],[0,0]))
    rejects(lambda:ld.sympy_worksheet([x*0.1,y],[x,y],[0,0]))
    rejects(lambda:ld.sympy_worksheet([1/x,y],[x,y],[0,0]))
    rejects(lambda:ld.sympy_worksheet([a*x,y],[x,y],[0,0]))
    rejects(lambda:statement(json.dumps(sheet).encode(),'stable'))
    print('59 legacy identifiers withheld, specification pinned, input transport and worksheet controls passed')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    run()
