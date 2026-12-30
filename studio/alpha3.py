"""Exact normal-form branches and transverse variational solutions."""
from pathlib import Path
from nonlinear190 import q,lit,require

def branch(d):
    require(set(d)=={'schema','b','offset','exp','saturation','shear','omega'},'branch input')
    b,e,k,h,c,w=[q(d[j]) for j in ('b','offset','exp','saturation','shear','omega')]
    require(w>0 and h>=0 and e>=0 and b/2+e>0,'positive radius and frequency, nonnegative offset and saturation required')
    a=e*e-b*b/4
    src=Path(__file__).with_name('Branch.lean').read_text()
    rows=[]
    for i,s in enumerate(sorted({b/2+e,b/2-e})):
        if s<=0:continue
        A,B,K,H,C,W,S=map(lit,(a,b,k,h,c,w,s))
        op='<' if 2*s>b else '>' if 2*s<b else '='
        status={'<':'attracting','>':'repelling','=':'neutral'}[op]
        src+=f"""
theorem response{i} :
    (∃ X Y : ℝ → ℝ, X 0 ≠ X (π/{W}) ∧ Function.Periodic X (2*π/{W}) ∧
      Function.Periodic Y (2*π/{W}) ∧ ∀ t, radius {C} (X t) (Y t)={S} ∧
      HasDerivAt X (U {A} {B} {K} {H} {C} {W} (X t) (Y t)) t ∧
      HasDerivAt Y (V {A} {B} {K} {H} {C} {W} (X t) (Y t)) t) ∧
    HasDerivAt (drift {A} {B} {K} {H}) (rate {B} {K} {H} {S}) {S} ∧
    (∃ R : ℝ → ℝ, R 0=1 ∧ (∀ t, HasDerivAt R (rate {B} {K} {H} {S}*R t) t) ∧
      R (2*π/{W})=exp (rate {B} {K} {H} {S}*(2*π/{W}))) ∧
    exp (rate {B} {K} {H} {S}*(2*π/{W})) {op} 1 := by
  have hz : amp {A} {B} {S}=0 := by norm_num [amp]
  have r := transverse {A} {B} {K} {H} {S} (2*π/{W}) (by norm_num) (by norm_num) hz
  refine ⟨orbit _ _ _ _ _ _ _ (by norm_num) (by norm_num) hz,r.1,r.2,?_⟩
"""
        if op=='=':src+='  norm_num [rate]\n'
        else:
            src+=f"  have g : 0 < 2*{S}*gain {K} {H} {S}*(2*π/{W}) := by unfold gain; positivity\n"
            src+='  apply '+('Real.exp_lt_one_iff' if op=='<' else 'Real.one_lt_exp_iff')+'.mpr\n  unfold rate; linarith only [g]\n'
        rows.append(dict(radius_squared=str(s),stability=status,exponent_factor=str(2*s*(b-2*s)/(1+h*s)),exp_argument=str(-k*s)))
    return src+'end GlobalCheck\n',dict(scope='Sheared periodic branches and transverse scalar Floquet solutions',a=str(a),period_pi=str(2/w),cycles=rows)
