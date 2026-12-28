import LeanCAP.Geometry
import LeanCAP.FoldData
import LeanCAP.Backtrack
import LeanCAP.Adaptive
open Set Metric Function
noncomputable section
namespace LeanCAP.Turn
def A := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
def q : NNReal := ⟨3/4,by norm_num⟩
def pack (z : E) : Box.V 2 := ![z.1,z.2]
def tilt (d : ℝ) := X + d • Y
def aug (d : ℝ) (z : E) := (F z, tilt d z)
def Jd (d : ℝ) (z : E) := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (J z)).prod (tilt d)

theorem pack_le (z w : E) : dist (pack z) (pack w) ≤ dist z w := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  rw [Prod.dist_eq]
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem imported (z : E) : FoldData.F (pack z) = ![z.1,F z] := by
  funext i; fin_cases i <;> simp [FoldData.F,pack,F]; ring

theorem update (d s : ℝ) (z : E) : step F (tilt d) A s z =
    (s-d*z.2,FoldData.T (pack z) 1) := by
  change (z.1-(z.1+d*z.2-s),z.2-F z) = _
  simp [F,FoldData.T,pack]
  ring

theorem contraction {d : ℝ} (hd : |d| ≤ 3/4) (s : ℝ) :
    LipschitzOnWith q (step F (tilt d) A s) (closedBall (0:E) (1/8)) := by
  have shift (z : E) (hz : z ∈ closedBall (0:E) (1/8)) :
      pack z ∈ closedBall 0 (1/8) := by
    have eq : pack 0 = 0 := by funext i; fin_cases i <;> rfl
    rw [mem_closedBall,← eq]
    exact (pack_le z 0).trans hz
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  rw [update,update,Prod.dist_eq]
  change max (dist (s-d*z.2) (s-d*w.2)) (dist (FoldData.T (pack z) 1)
    (FoldData.T (pack w) 1)) ≤ (3/4)*dist z w
  refine max_le ?_ ?_
  · rw [Real.dist_eq,show s-d*z.2-(s-d*w.2) = d*(w.2-z.2) by ring,abs_mul,
      ← Real.dist_eq,dist_comm w.2,Prod.dist_eq]
    exact mul_le_mul hd (le_max_right _ _) dist_nonneg (by norm_num)
  · rw [Real.dist_eq]
    exact (FoldData.row1.lip _ (shift z hz) _ (shift w hw)).trans
      (mul_le_mul_of_nonneg_left (pack_le z w) (by norm_num))

theorem derivative (d : ℝ) (z : E) : HasFDerivAt (aug d) (Jd d z) z :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z (jac z)).prodMk (tilt d).hasFDerivAt

theorem uniform {d : ℝ} (hd : |d| ≤ 3/4) (z : E) (hz : dist z 0 < 1/8) :
    ∃ e : E ≃L[ℝ] E, HasFDerivAt (aug d) e.toContinuousLinearMap z ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 4 := by
  have k := (hasFDerivAt_id (𝕜 := ℝ) z).sub (A.hasFDerivAt.comp z (derivative d z))
  have h : HasFDerivAt (step F (tilt d) A 0) (ContinuousLinearMap.id ℝ E - A.comp (Jd d z)) z := by
    have t : step F (tilt d) A 0 = id - A ∘ aug d := by ext <;> simp [step,aug]
    rw [t]; exact k
  have defect := h.le_of_lipschitzOn (closedBall_mem_nhds_of_mem (mem_ball.mpr hz)) (contraction hd 0)
  obtain ⟨e,he,u⟩ := inverseBound _ A Prod.swap_injective q (by change (3/4:ℝ) < 1; norm_num) defect
  have bd : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one (by
    intro x
    change ‖(x.2,x.1)‖ ≤ 1*‖x‖
    simp [Prod.norm_def,max_comm])
  refine ⟨e,by rw [he]; exact derivative d z,u.trans ?_⟩
  change ‖A‖ / (1-3/4) ≤ 4
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1-3/4)]; linarith
end LeanCAP.Turn
