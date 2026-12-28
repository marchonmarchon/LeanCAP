import LeanCAP.Implicit
open Set
noncomputable section
namespace LeanCAP.Implicit

def poly (n : ℕ) (c x : ℝ) := x^(n+1) + c*x
def slopeAt (n : ℕ) (c x : ℝ) := ((n:ℝ)+1)*x^n+c

theorem polyCheck {n : ℕ} {c m r h q : ℝ}
    (mp : 0 < m) (rp : 0 < r) (ru : r ≤ 1) (hp : 0 < h)
    (nn : 0 ≤ q) (sm : q < 1) (sl : h < (1-q)*r)
    (lo : 1-m*slopeAt n c (1-r) ≤ q/2)
    (hi : -(q/2) ≤ 1-m*slopeAt n c (1+r)) :
    Check (poly n c) m r h q := by
  have der (x) : HasDerivAt (g (poly n c) m) (1-m*slopeAt n c x) x := by
    have h₁ := (hasDerivAt_id' x).pow (n+1)
    have h₂ := (hasDerivAt_id' x).const_mul c
    simpa [g,poly,slopeAt,Pi.pow_def,Pi.add_def,Pi.sub_def] using
      (hasDerivAt_id' x).sub ((h₁.add h₂).const_mul m)
  refine ⟨mp.ne',rp,hp,nn,sm,sl,fun x _ => (der x).differentiableAt,?_⟩
  intro x hx
  rw [(der x).deriv,Real.norm_eq_abs,abs_le]
  have mono : MonotoneOn (slopeAt n c) (Ici 0) := by
    intro a ha b _ h
    exact add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h n)
      (by positivity : 0 ≤ (n:ℝ)+1)) _
  have a : 0 ≤ 1-r := by linarith
  have b := a.trans hx.1
  constructor
  · linarith [mul_le_mul_of_nonneg_left (mono b (b.trans hx.2) hx.2) mp.le]
  · linarith [mul_le_mul_of_nonneg_left (mono a b hx.1) mp.le]

theorem polyRun {n : ℕ} {c m r h q m' j q' : ℝ} (cp : 0 < c) (ru : r ≤ 1)
    (C : Check (poly n c) m r h q) (D : Check (poly n c) m' r j q') :
    Trace (poly n c) r h j := by
  apply C.run D
  intro x hx y _ xy
  exact add_lt_add_of_le_of_lt (pow_le_pow_left₀ (by linarith [hx.1]) xy.le (n+1))
    (mul_lt_mul_of_pos_left xy cp)
end LeanCAP.Implicit
