import LeanCAP.Section
namespace LeanCAP.PAL
open Cert Metric Set Function Fixed
variable {n : ℕ} {G : Sys (n+1)} {C : Piece n}

def Tracks (G : Sys (n+1)) (C : Piece n) (u : ℝ → Vec (n+1)) : Prop :=
  ContinuousOn u (span C) ∧ ∀ s ∈ span C, sys G (u s) = target n s ∧
    dist (u s) (center C.d) ≤ dec C.d.r/2 ∧
    ∀ x ∈ inBox C, sys G x = target n s → x = u s

theorem uniform (h : test G C = true) : ∃ u, Tracks G C u := by
  obtain ⟨hr,_,res,bd⟩ := estimates h
  let B := mat C.d
  let c := center C.d
  let r := dec C.d.r
  let T (s : ℝ) (x) := x - B (sys G x - target n s)
  have hf : Differentiable ℝ (sys G) := differentiable_pi.mpr fun i =>
    (G i).real.smooth.differentiable (by norm_num)
  have der (s : ℝ) (x) : HasFDerivAt (T s)
      (ContinuousLinearMap.id ℝ _ - B.comp (fderiv ℝ (sys G) x)) x :=
    (hasFDerivAt_id x).sub (B.hasFDerivAt.comp x ((hf x).hasFDerivAt.sub_const _))
  have lip (s) (x) (hx : x ∈ inBox C) (y) (hy : y ∈ inBox C) :
      dist (T s x) (T s y) ≤ (1/2:ℝ)*dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => (der s z).differentiableAt) (fun z hz => by rw [(der s z).fderiv]; exact bd z hz)
      (convex_closedBall c r) hy hx
  have ex (s : ℝ) (hs : s ∈ span C) : ∃! x, x ∈ inBox C ∧ sys G x = target n s := by
    have a := regularZero (fun x => sys G x - target n s) B c r hr
      (hf.sub_const _) (res s hs) (fun x hx => by rw [((hf x).hasFDerivAt.sub_const _).fderiv]; exact bd x hx)
    simpa only [sub_eq_zero] using a.1
  have aux (s) : ∃ x, s ∈ span C → x ∈ inBox C ∧ sys G x = target n s := by
    by_cases hs : s ∈ span C
    · obtain ⟨x,hx,_⟩ := ex s hs
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun a => (hs a).elim⟩
  choose u hu using aux
  have fix (s) (hs : s ∈ span C) : T s (u s) = u s := by simp [T,(hu s hs).2]
  have est (s) (hs : s ∈ span C) (x) (hx : x ∈ inBox C) :
      (1/2:ℝ)*dist (u s) x ≤ dist (T s x) x := by
    have a := lip s _ (hu s hs).1 _ hx
    rw [fix s hs] at a
    linarith [dist_triangle (u s) (T s x) x]
  refine ⟨u,?_,?_⟩
  · intro s hs
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have ct : Continuous (fun t => T t (u s)) := by unfold T target; fun_prop
    have lim := (ct.tendsto s).mono_left (nhdsWithin_le_nhds (s := span C))
    rw [fix s hs] at lim
    filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp lim _ (half_pos he)] with t ht hdist
    linarith [est t ht _ (hu s hs).1]
  · intro s hs
    refine ⟨(hu s hs).2,?_,fun x hx e => (ex s hs).unique ⟨hx,e⟩ (hu s hs)⟩
    have g : dist (T s c) c ≤ r/4 := by simpa [T,dist_eq_norm] using res s hs
    change dist (u s) c ≤ r/2
    linarith [est s hs c (mem_closedBall_self hr.le)]
end LeanCAP.PAL
