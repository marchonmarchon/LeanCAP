import LeanCAP.Enclosure
open Set Metric Filter Topology
noncomputable section
namespace LeanCAP.Turn
abbrev Chart (d h : ℝ) := Branch F (tilt d) (fun _ => 0) (Icc (-h) h) (1/8)
def First (trial h : ℝ) :=
  ∃ n : ℕ, h = trial*(1/2:ℝ)^n ∧ h < (1-3/4)*(1/8) ∧
    ∀ i < n, (1-3/4)*(1/8) ≤ trial*(1/2:ℝ)^i

theorem chooseStep {t : ℝ} (hp : 0 < t)
    (prev : (1-3/4)*(1/8) ≤ t*(1/2:ℝ)^3)
    (fit : t*(1/2:ℝ)^4 < (1-3/4)*(1/8)) : First t (t*(1/2:ℝ)^4) := by
  obtain ⟨n,good,bad⟩ := Implicit.halve hp (by norm_num : (3/4:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1/8)
  have le : n ≤ 4 := le_of_not_gt fun e => fit.not_ge (bad 4 e)
  have ge : 4 ≤ n := by
    by_contra! e
    have k : n ≤ 3 := by omega
    exact good.not_ge (prev.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) k) hp.le))
  have eq := le_antisymm le ge
  subst n
  exact ⟨4,rfl,good,bad⟩

theorem chart {d h t : ℝ} (hd : |d| ≤ 3/4) (f : First t h) :
    Nonempty (Chart d h) := by
  obtain ⟨_,_,fit,_⟩ := f
  apply Tube.validate
  refine ⟨A,Prod.swap_injective,continuousOn_const,by norm_num,q,
    by change (3/4:ℝ) < 1; norm_num,?_,fun s _ => contraction hd s⟩
  intro s hs
  rw [update,Prod.dist_eq]
  simp [pack,FoldData.T,q]
  first | exact (abs_le.mpr hs).trans_lt fit | linarith [abs_le.mpr hs]

theorem zero {d h : ℝ} (B : Chart d h) (hp : 0 < h) : B.path 0 = 0 := by
  symm
  exact B.unique 0 ⟨by linarith,hp.le⟩ 0 (mem_closedBall_self (by norm_num))
    ⟨by simp [F],map_zero _⟩

theorem identify {d h : ℝ} (B : Chart d h) (hp : 0 < h) {u : ℝ → E}
    (hu : ContinuousAt u 0) (uz : u 0 = 0) (root : ∀ᶠ t in 𝓝 0, F (u t) = 0) :
    ∀ᶠ t in 𝓝 0, u t = B.path (tilt d (u t)) := by
  have m : Icc (-h) h ∈ 𝓝 (tilt d (u 0)) := by
    rw [uz,map_zero]; exact Icc_mem_nhds (by linarith) hp
  have b : closedBall (0:E) (1/8) ∈ 𝓝 (u 0) := by
    rw [uz]; exact closedBall_mem_nhds _ (by norm_num)
  filter_upwards [root,hu.preimage_mem_nhds b,
    ((tilt d).continuous.continuousAt.comp hu).preimage_mem_nhds m] with t ht hx hs
  exact B.unique _ hs _ hx ⟨ht,rfl⟩

theorem positive (z : E) (root : F z = 0)
    (ne : z ≠ 0) : 0 < z.2 := by
  unfold F at root
  by_contra! h
  apply ne
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
    nlinarith [sq_nonneg (z.1+z.2),sq_nonneg z.1,sq_nonneg z.2]

theorem separate (z : E) (hz : dist z 0 < 1/8) (root : F z = 0)
    (neg : z.1 < 0) : tilt (1/2) z < 0 := by
  have pos := positive z root (by intro e; rw [e] at neg; exact lt_irrefl _ neg)
  simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,abs_lt] at hz
  unfold F at root
  change z.1 + 1/2*z.2 < 0
  nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le pos.le,
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hz.1.1] : 0 ≤ z.1+1/8) neg.le,
    mul_nonpos_of_nonneg_of_nonpos pos.le (by linarith [hz.2.2] : z.2-1/8 ≤ 0)]

end LeanCAP.Turn
