"""Sufficient conditions for interval-valued numerical shooting data."""
from nonlinear190 import q,lit,require


def tube(d):
    require(set(d)=={'schema','section','endpoints','error','jacobian'},'bad tube')
    for key in ('section','endpoints','jacobian'):
        require(type(d[key]) is list and len(d[key])==2,'expected two values')
    l,h=map(q,d['section'])
    a,b=map(q,d['endpoints'])
    lo,hi=map(q,d['jacobian'])
    e=q(d['error'])
    bound=max(abs(lo),abs(hi))
    require(l<h and 0<=e and a-e>l and b+e<h and lo<=hi and bound<1,'unresolved interval shooting conditions')
    S=f'Set.Icc {lit(l)} {lit(h)}'
    src=f"""import LeanCAP.Dynamics
namespace GlobalCheck
theorem result (P J : ℝ → ℝ)
    (left : |P {lit(l)}-{lit(a)}| ≤ {lit(e)})
    (right : |P {lit(h)}-{lit(b)}| ≤ {lit(e)})
    (flow : ∀ x ∈ {S}, HasDerivAt P (J x) x)
    (jac : ∀ x ∈ {S}, {lit(lo)} ≤ J x ∧ J x ≤ {lit(hi)}) :
    ∃ z ∈ Set.Ioo {lit(l)} {lit(h)}, P z=z ∧ |J z|<1 ∧
      ∀ y ∈ {S}, P y=y → y=z := by
  apply LeanCAP.Dynamics.encloseReturn P J {lit(l)} {lit(h)} {lit(a)} {lit(b)} {lit(e)} {lit(bound)}
    (by norm_num) (by norm_num) (by norm_num) left right (by norm_num) flow
  intro x hx
  obtain ⟨u,v⟩ := jac x hx
  rw [abs_le]; constructor <;> linarith
#print axioms result
end GlobalCheck
"""
    return src,dict(scope='conditional on endpoint and full derivative enclosures for the true return map',
                    interval=d['section'],max_multiplier=str(bound),conditional=True)
