import LeanCAP.Track
open Set Metric Filter Topology
noncomputable section
namespace LeanCAP.Turn
def l : ℝ := 1/64
def r : ℝ := 3/128

theorem join (B : Chart 0 l) (C : Chart (1/2) r) :
    ∃ D : Arc F (-l) r, EqOn D.path B.path (Icc (-l) 0) ∧
      EqOn D.path C.path (Icc 0 r) ∧ InjOn D.path (Icc (-l) r) := by
  have hl : 0 < l := by norm_num [l]
  have hr : 0 < r := by norm_num [r]
  have sub : Icc (-l) 0 ⊆ Icc (-l) l := Icc_subset_Icc le_rfl hl.le
  let U : Arc F (-l) 0 := ⟨B.path,B.cont.mono sub,fun t ht => (B.root t (sub ht)).1⟩
  have z : tilt (1/2) (U.path 0) = 0 := by
    change tilt _ (B.path 0) = 0
    rw [zero B hl,map_zero]
  obtain ⟨D,a,b,i⟩ := U.switch C (by linarith) hr.le 1 one_ne_zero
    (by intro t ht; rw [z]; simp; exact ⟨by linarith [ht.1],ht.2⟩)
    (by change dist (B.path 0) 0 ≤ 1/8; rw [zero B hl,dist_self]; norm_num)
  have R : EqOn D.path C.path (Icc 0 r) := by
    intro t ht; rw [b ht,z]; simp
  have sep (t) (ht : t ∈ Icc (-l) r) (e : t < 0) : tilt (1/2) (D.path t) < 0 := by
    have k := sub (show t ∈ Icc (-l) 0 from ⟨ht.1,e.le⟩)
    rw [a ⟨ht.1,e.le⟩]
    have h := (B.root t k).2
    simp [tilt,X] at h
    exact separate _ (B.inside t k) (B.root t k).1 (h.trans_lt e)
  have ge (t) (ht : t ∈ Icc (-l) r) (e : 0 ≤ t) : 0 ≤ tilt (1/2) (D.path t) := by
    rw [R ⟨e,ht.2⟩,(C.root t ⟨by linarith,ht.2⟩).2]; exact e
  refine ⟨D,a,R,?_⟩
  intro x hx y hy eq
  rcases lt_or_ge x 0 with u|u <;> rcases lt_or_ge y 0 with v'|v'
  · rw [a ⟨hx.1,u.le⟩,a ⟨hy.1,v'.le⟩] at eq
    exact B.injective (sub ⟨hx.1,u.le⟩) (sub ⟨hy.1,v'.le⟩) eq
  · exact ((sep x hx u).not_ge (eq.symm ▸ ge y hy v')).elim
  · exact ((sep y hy v').not_ge (eq ▸ ge x hx u)).elim
  · exact i ⟨u,hx.2⟩ ⟨v',hy.2⟩ eq

def Regular (d : ℝ) (z : E) := ∃ e : E ≃L[ℝ] E,
  HasFDerivAt (aug d) e.toContinuousLinearMap z ∧ ‖e.symm.toContinuousLinearMap‖ ≤ 4

/-- Both charts coincide locally with the Fredholm solution after section reparametrization. -/
theorem benchmark :
    First (1/4) l ∧ First (3/8) r ∧
    ∃ (B : Chart 0 l) (C : Chart (1/2) r) (D : Arc F (-l) r) (u : ℝ → E) (a b m : ℝ),
      EqOn D.path B.path (Icc (-l) 0) ∧ EqOn D.path C.path (Icc 0 r) ∧
      InjOn D.path (Icc (-l) r) ∧ D.path 0 = 0 ∧
      (∀ t ∈ Icc (-l) r, dist (D.path t) 0 < 1/8 ∧ Regular 0 (D.path t) ∧
        Regular (1/2) (D.path t) ∧ (t ≠ 0 → 0 < (D.path t).2)) ∧
      u 0 = 0 ∧ deriv u 0 = v ∧ (deriv (deriv u) 0).2 = 2 ∧
      Fold (Y ∘ u) a b 0 m ∧
      (∀ᶠ t in 𝓝 (0:ℝ), H (u t) = (0,t) ∧ u t = B.path t ∧
        u t = C.path (tilt (1/2) (u t))) := by
  have hl : 0 < l := by norm_num [l]
  have hr : 0 < r := by norm_num [r]
  have h₁ : First (1/4) l := by
    rw [show l = 1/4*(1/2:ℝ)^4 by norm_num [l]]
    exact chooseStep (by norm_num) (by norm_num) (by norm_num)
  have h₂ : First (3/8) r := by
    rw [show r = 3/8*(1/2:ℝ)^4 by norm_num [r]]
    exact chooseStep (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B⟩ := chart (d := 0) (by norm_num) h₁
  obtain ⟨C⟩ := chart (d := 1/2) (by norm_num) h₂
  obtain ⟨D,L,R,inj⟩ := join B C
  have dz := (L (show (0:ℝ) ∈ Icc (-l) 0 from ⟨by linarith,le_rfl⟩)).trans (zero B hl)
  obtain ⟨u,U,a,b,m,op,mem,uz,du,dd,fold,local'⟩ := fredholmFold data
    (s := 0) (by norm_num [H,F]) smooth.contDiffAt baseJac (by simp [hessian])
  have interior : (0:ℝ) ∈ Ioo a b := fold.elim (fun k => k.inside) (fun k => k.inside)
  have nb := Icc_mem_nhds interior.1 interior.2
  have cu := (local' 0 (Ioo_subset_Icc_self interior)).1.continuousAt
  have eq : ∀ᶠ t in 𝓝 (0:ℝ), H (u t) = (0,t) := by
    filter_upwards [nb] with t ht
    exact ((local' t ht).2.2 _ (local' t ht).2.1).mpr rfl
  have roots : ∀ᶠ t in 𝓝 (0:ℝ), F (u t) = 0 := eq.mono fun _ ht => congrArg Prod.fst ht
  have agree := identify B hl cu uz roots
  refine ⟨h₁,h₂,B,C,D,u,a,b,m,L,R,inj,dz,?_,uz,du,?_,?_,?_⟩
  · intro t ht
    have bd : dist (D.path t) 0 < 1/8 := by
      rcases le_total t 0 with h|h
      · rw [L ⟨ht.1,h⟩]; exact B.inside t ⟨ht.1,h.trans hl.le⟩
      · rw [R ⟨h,ht.2⟩]; exact C.inside t ⟨by linarith,ht.2⟩
    exact ⟨bd,uniform (by norm_num) _ bd,uniform (by norm_num) _ bd,
      fun ne => positive _ (D.root t ht) (fun e => ne (inj ht ⟨by linarith,hr.le⟩ (e.trans dz.symm)))⟩
  · simpa [Y,hessian] using dd
  · rcases fold with h|h
    · exact h
    · have nonneg (t) (ht : t ∈ Icc a b) : 0 ≤ (u t).2 := by
        by_cases e : u t = 0
        · simp [e]
        exact (positive _ (congrArg Prod.fst (((local' t ht).2.2 _ (local' t ht).2.1).mpr rfl)) e).le
      have ha : a ∈ Icc a b := ⟨le_rfl,interior.1.le.trans interior.2.le⟩
      have ge := h.lower a ha
      have lt := h.one a ha
      simp [Y,uz] at ge lt
      exact (interior.1.ne (lt (le_antisymm ge (nonneg a ha)))).elim
  · filter_upwards [eq,agree,identify C hr cu uz roots] with t ht h k
    have e : (u t).1 = t := congrArg Prod.snd ht
    exact ⟨ht,by simpa [tilt,X,e] using h,k⟩
end LeanCAP.Turn
