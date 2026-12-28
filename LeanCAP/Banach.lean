import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import LeanCAP.Crossing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
open Set Metric Filter Topology
noncomputable section
namespace LeanCAP
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {H : E → Y × ℝ} {x : E} {s : ℝ} {e : E ≃L[ℝ] Y × ℝ}

def tangent (e : E ≃L[ℝ] Y × ℝ) := e.symm (0,1)
def acceleration (H : E → Y × ℝ) (x : E) (e : E ≃L[ℝ] Y × ℝ) :=
  e.symm (-(fderiv ℝ (fderiv ℝ H) x (tangent e) (tangent e)))

theorem jets {u : ℝ → E} (hu : ContDiffAt ℝ 2 u s) (hx : u s = x)
    (h : ContDiffAt ℝ 2 H x) (d : HasFDerivAt H e.toContinuousLinearMap x)
    (eq : ∀ᶠ t in 𝓝 s, H (u t) = (0,t)) :
    deriv u s = tangent e ∧ deriv (deriv u) s = acceleration H x e := by
  subst x
  have vel : ∀ᶠ t in 𝓝 s, fderiv ℝ H (u t) (deriv u t) = (0,1) := by
    filter_upwards [hu.eventually (by simp),hu.continuousAt.eventually (h.eventually (by simp)),
      eventually_eventually_nhds.mpr eq] with t ut ht et
    have k := (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (ut.differentiableAt (by norm_num)).hasDerivAt
    exact k.unique (((hasDerivAt_const t (0 : Y)).prodMk (hasDerivAt_id' t)).congr_of_eventuallyEq et)
  have v := vel.self_of_nhds
  rw [d.fderiv] at v
  have vt : deriv u s = tangent e := e.injective (by rw [tangent,e.apply_symm_apply]; exact v)
  have dh : ContDiffAt ℝ 1 (fderiv ℝ H) (u s) := h.fderiv_right (by norm_num)
  have du : ContDiffAt ℝ 1 (deriv u) s := hu.derivWithin (by norm_num)
  have k := ((dh.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
    (hu.differentiableAt (by norm_num)).hasDerivAt).clm_apply (du.differentiableAt (by norm_num)).hasDerivAt
  have w := k.unique ((hasDerivAt_const s ((0,1) : Y × ℝ)).congr_of_eventuallyEq vel)
  change fderiv ℝ (fderiv ℝ H) (u s) (deriv u s) (deriv u s) +
    fderiv ℝ H (u s) (deriv (deriv u) s) = 0 at w
  rw [vt,d.fderiv] at w
  refine ⟨vt,e.injective ?_⟩
  rw [acceleration,e.apply_symm_apply]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans w)

theorem localMinimum {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f s)
    (z : deriv f s = 0) (pos : 0 < deriv (deriv f) s)
    {R : ℝ → Prop} (near : ∀ᶠ t in 𝓝 s, R t) :
    ∃ a b h, Fold f a b s h ∧ ∀ t ∈ Icc a b, R t := by
  have hd : ContDiffAt ℝ 1 (deriv f) s := hf.derivWithin (by norm_num)
  have hdd : ContDiffAt ℝ 0 (deriv (deriv f)) s := hd.derivWithin (by norm_num)
  let k := deriv (deriv f) s / 4
  have hk : 0 < k := by unfold k; linarith
  have ev : ∀ᶠ t in 𝓝 s, R t ∧ ContDiffAt ℝ 2 f t ∧ ContDiffAt ℝ 1 (deriv f) t ∧
      2*k < deriv (deriv f) t := near.and ((hf.eventually (by simp)).and
        ((hd.eventually (by simp)).and (hdd.continuousAt.eventually
          (lt_mem_nhds (by unfold k; linarith : 2*k < deriv (deriv f) s)))))
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ev
  rw [Real.closedBall_eq_Icc] at sub
  let a := s-r
  let b := s+r
  have ac : a < s := by unfold a; linarith
  have cb : s < b := by unfold b; linarith
  have mid : s ∈ Icc a b := ⟨ac.le,cb.le⟩
  have mono : StrictMonoOn (deriv f) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht =>
      (sub ht).2.2.1.continuousAt.continuousWithinAt)
      (fun t ht => (by linarith : 0 < 2*k).trans (sub (interior_subset ht)).2.2.2)
  have ab := ac.trans cb
  obtain ⟨c,hc,dc,_,fold⟩ := quantitativeFold (a := a) (b := b) (f := f)
    (d := deriv f) (dd := deriv (deriv f)) hk ab
    (fun t ht => ((sub ht).2.1.differentiableAt (by norm_num)).hasDerivAt)
    (fun t ht => ((sub ht).2.2.1.differentiableAt (by norm_num)).hasDerivAt)
    (fun t ht => (sub ht).2.2.2.le)
    ((mono (left_mem_Icc.mpr ab.le) mid ac).trans_eq z)
    (z.symm.trans_lt (mono mid (right_mem_Icc.mpr ab.le) cb))
  have e := mono.injOn (Ioo_subset_Icc_self hc) mid (dc.trans z.symm)
  subst c
  exact ⟨a,b,_,fold,fun _ ht => (sub ht).1⟩

/-- The oriented bordered simple fold criterion. Reverse P for an upper fold. -/
theorem simpleFold [CompleteSpace E] (P : E →L[ℝ] ℝ)
    (base : H x = (0,s)) (h : ContDiffAt ℝ 2 H x)
    (d : HasFDerivAt H e.toContinuousLinearMap x)
    (critical : P (tangent e) = 0) (bend : 0 < P (acceleration H x e)) :
    ∃ (u : ℝ → E) (U : Set E) (a b height : ℝ), IsOpen U ∧ x ∈ U ∧ u s = x ∧
      deriv u s = tangent e ∧ deriv (deriv u) s = acceleration H x e ∧
      Fold (P ∘ u) a b s height ∧
      ∀ t ∈ Icc a b, ContDiffAt ℝ 2 u t ∧ u t ∈ U ∧
        ∀ y ∈ U, H y = (0,t) ↔ y = u t := by
  let g := h.toOpenPartialHomeomorph H d (by norm_num)
  have mem : x ∈ g.source := h.mem_toOpenPartialHomeomorph_source d (by norm_num)
  have target : ((0,s) : Y × ℝ) ∈ g.target := by
    rw [← base]
    exact g.map_source mem
  let j := fun t : ℝ => ((0,t) : Y × ℝ)
  let u := g.symm ∘ j
  have hx : u s = x := by
    change g.symm (0,s) = x
    rw [← base]
    exact g.left_inv mem
  have hg : ContDiffAt ℝ 2 g.symm (j s) := by
    change ContDiffAt ℝ 2 g.symm (0,s)
    rw [← base]
    exact h.to_localInverse d (by norm_num)
  have hj : ContDiff ℝ 2 j := contDiff_const.prodMk contDiff_id
  have hu : ContDiffAt ℝ 2 u s := hg.comp s hj.contDiffAt
  have near : ∀ᶠ t in 𝓝 s, j t ∈ g.target :=
    hj.continuous.continuousAt.eventually (g.open_target.mem_nhds target)
  have eq : ∀ᶠ t in 𝓝 s, H (u t) = (0,t) := near.mono fun _ ht => g.right_inv ht
  obtain ⟨v,w⟩ := jets hu hx h d eq
  have hp : ContDiffAt ℝ 2 (P ∘ u) s := P.contDiff.contDiffAt.comp s hu
  have proj : deriv (P ∘ u) =ᶠ[𝓝 s] P ∘ deriv u := by
    filter_upwards [hu.eventually (by simp)] with t ht
    exact (P.hasFDerivAt.comp_hasDerivAt t
      (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
  have du : ContDiffAt ℝ 1 (deriv u) s := hu.derivWithin (by norm_num)
  have dd := (P.hasFDerivAt.comp_hasDerivAt s
    (du.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [w] at dd
  obtain ⟨a,b,m,fold,all⟩ := localMinimum hp
    (proj.self_of_nhds.trans ((congrArg P v).trans critical))
    (by rw [proj.deriv_eq,dd]; exact bend) ((hu.eventually (by simp)).and near)
  refine ⟨u,g.source,a,b,m,g.open_source,mem,hx,v,w,fold,?_⟩
  intro t ht
  obtain ⟨ut,tg⟩ := all t ht
  refine ⟨ut,g.map_target tg,?_⟩
  intro y hy
  constructor
  · intro z
    exact (g.left_inv hy).symm.trans (congrArg g.symm z)
  · rintro rfl
    exact g.right_inv tg

/-- A continuous validated path inherits smoothness from the local section inverse. -/
theorem regularSection [CompleteSpace E] {u : ℝ → E}
    (hu : ContinuousAt u s) (h : ContDiffAt ℝ 2 H (u s))
    (d : HasFDerivAt H e.toContinuousLinearMap (u s))
    (eq : ∀ᶠ t in 𝓝 s, H (u t) = (0,t)) :
    ContDiffAt ℝ 2 u s ∧ deriv u s = tangent e ∧
      deriv (deriv u) s = acceleration H (u s) e := by
  let g := h.toOpenPartialHomeomorph H d (by norm_num)
  let j := fun t : ℝ => ((0,t) : Y × ℝ)
  have hj : ContDiff ℝ 2 j := contDiff_const.prodMk contDiff_id
  have hg : ContDiffAt ℝ 2 g.symm (j s) := by
    change ContDiffAt ℝ 2 g.symm (0,s)
    rw [← eq.self_of_nhds]
    exact h.to_localInverse d (by norm_num)
  have mem : u s ∈ g.source := h.mem_toOpenPartialHomeomorph_source d (by norm_num)
  have agree : u =ᶠ[𝓝 s] g.symm ∘ j := by
    filter_upwards [hu.eventually (g.open_source.mem_nhds mem),eq] with t ht he
    exact (g.left_inv ht).symm.trans (congrArg g.symm he)
  have smooth := (hg.comp s hj.contDiffAt).congr_of_eventuallyEq agree
  exact ⟨smooth,jets smooth rfl h d eq⟩

theorem Branch.jetsAt [CompleteSpace E] {F : E → Y} {p : ℝ → E} {I : Set ℝ}
    {L : E →L[ℝ] ℝ} {r : ℝ} (B : Branch F L p I r) (hs : I ∈ 𝓝 s)
    (h : ContDiffAt ℝ 2 (fun z => (F z,L z)) (B.path s))
    (d : HasFDerivAt (fun z => (F z,L z)) e.toContinuousLinearMap (B.path s)) :
    ContDiffAt ℝ 2 B.path s ∧ deriv B.path s = tangent e ∧
      deriv (deriv B.path) s = acceleration (fun z => (F z,L z)) (B.path s) e := by
  apply regularSection (B.cont.continuousAt hs) h d
  filter_upwards [hs] with t ht
  exact Prod.ext (B.root t ht).1 (B.root t ht).2
end LeanCAP
