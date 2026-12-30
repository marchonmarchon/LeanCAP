import LeanCAP.Spectral

noncomputable section
namespace LeanCAP.Robust
open LeanCAP.Spectral

/-- A real interval for each coefficient of a monic cubic gives a
uniform certificate by an endpoint comparison. -/
theorem cubicBox {a b c la lb lc uc : ℝ} (ha : la ≤ a) (hb : lb ≤ b)
    (hc : lc ≤ c) (hu : c ≤ uc) (pa : 0 < la) (pb : 0 < lb) (pc : 0 < lc)
    (gap : uc < la*lb) : Stable (cubic a b c) := by
  exact cubicStrict (pa.trans_le ha) (pb.trans_le hb) (pc.trans_le hc)
    (lt_of_le_of_lt hu (gap.trans_le (mul_le_mul ha hb pb.le (pa.trans_le ha).le)))

/-- If the upper endpoint of the constant coefficient is negative,
some characteristic root has positive real part. -/
theorem cubicGrowth {a b c u : ℝ} (hc : c ≤ u) (neg : u < 0) :
    Growing (cubic a b c) := by
  apply growth
  intro h
  exact neg.not_ge (((hurwitz a b c).mp h).2.2.1.trans hc)

/-- Exclude every quiet cubic by separating the box from the Hurwitz region. -/
theorem separatedGrowth {x y z A B c : ℝ} (hx : x ≤ A) (hy : y ≤ B)
    (hz : c ≤ z) (sep : A < 0 ∨ B < 0 ∨ A*B < c) :
    Growing (cubic x y z) := by
  apply growth
  intro h
  obtain ⟨px,py,_,gap⟩ := (hurwitz x y z).mp h
  rcases sep with hA | hB | hC
  · exact hA.not_ge (px.trans hx)
  · exact hB.not_ge (py.trans hy)
  · exact hC.not_ge (hz.trans (gap.trans (mul_le_mul hx hy py (px.trans hx))))

/-- Allow equality at the stability boundary without claiming strict decay. -/
theorem quietBox {x y z a b c C : ℝ} (hx : a ≤ x) (hy : b ≤ y)
    (hz : c ≤ z) (hu : z ≤ C) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (pc : 0 ≤ c) (gap : C ≤ a*b) : Quiet (cubic x y z) := by
  exact (hurwitz x y z).mpr ⟨pa.trans hx, pb.trans hy, pc.trans hz,
    hu.trans (gap.trans (mul_le_mul hx hy pb (pa.trans hx)))⟩

def lorenz (s r b x y z : ℝ) :=
  (s*(y-x),r*x-x*z-y,x*y-b*z)

/-- Arbitrary beta, positive sigma, rho above one. The nominal
equilibrium is independent of all three parameters. -/
theorem lorenzOrigin (s r b : ℝ) (hs : 0 < s) (hr : 1 < r) :
    lorenz s r b 0 0 0 = (0,0,0) ∧
    (∀ x y z : ℝ,
      HasDerivAt (fun t => (lorenz s r b (t*x) (t*y) (t*z)).1) (s*(y-x)) 0 ∧
      HasDerivAt (fun t => (lorenz s r b (t*x) (t*y) (t*z)).2.1) (r*x-y) 0 ∧
      HasDerivAt (fun t => (lorenz s r b (t*x) (t*y) (t*z)).2.2) (-b*z) 0) ∧
    Growing (det3 (-s) s 0 r (-1) 0 0 0 (-b)) := by
  refine ⟨by simp [lorenz],?_,?_⟩
  · intro x y z
    have dx := (hasDerivAt_id' (0:ℝ)).mul_const x
    have dy := (hasDerivAt_id' (0:ℝ)).mul_const y
    have dz := (hasDerivAt_id' (0:ℝ)).mul_const z
    refine ⟨?_,?_,?_⟩
    · convert (dy.sub dx).const_mul s using 1 <;> simp
    · convert (((dx.const_mul r).sub (dx.mul dz)).sub dy) using 1 <;> simp
    · convert ((dx.mul dy).sub (dz.const_mul b)) using 1 <;> simp
  · have g : Growing (quad (s+1) (s*(1-r))) := by
      apply growth
      rw [quadratic]
      exact fun h => (mul_neg_of_pos_of_neg hs (sub_neg.mpr hr)).not_ge h.2
    obtain ⟨z,hz,h⟩ := g
    refine ⟨z,?_,h⟩
    rw [show det3 (-s) s 0 r (-1) 0 0 0 (-b) z =
      (z+b)*quad (s+1) (s*(1-r)) z by unfold det3 quad; push_cast; ring,hz,mul_zero]

end LeanCAP.Robust
