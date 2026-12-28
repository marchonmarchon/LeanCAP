import LeanCAP.Stitch
import LeanCAP.CPass
import LeanCAP.Cubic
namespace LeanCAP.PAL.CubicData
open Cert Fixed Sparse Metric Set
noncomputable section
def sOf (x : ℝ) := 16*x + Cubic.f x/16

theorem orient : StrictMonoOn sOf (Icc (-1) 1) := by
  intro x hx y hy lt
  have a : 0 < (257 - (x*x+x*y+y*y))/16 := by
    nlinarith [hx.1,hx.2,hy.1,hy.2,sq_nonneg (x-y)]
  have e : sOf y - sOf x = (y-x)*((257 - (x*x+x*y+y*y))/16) := by
    unfold sOf Cubic.f
    ring
  exact sub_pos.mp (e.symm ▸ mul_pos (sub_pos.mpr lt) a)

theorem rel {v : Vec 2} {s : ℝ} (h : sys G v = target 1 s) :
    16*v 1 = Cubic.f (v 0) ∧ sOf (v 0) = s := by
  have a := congrFun h 0
  have b := congrFun h 1
  norm_num [sys,G,cubic,Code.real,Formula.eval,target,Formula.axis,show Fin.last 1 = (1 : Fin 2) from rfl] at a b
  unfold sOf Cubic.f
  constructor <;> linarith

theorem lo : dec p0.lo = -16 := by norm_num [dec,p0,D]
theorem hi : dec p15.hi = 16 := by norm_num [dec,p15,D]
theorem ending : finish p0 rest = 16 := by simpa only [rest,finish] using hi

theorem through :
    ∃ u, Covers G p0 rest u ∧ InjOn u (Icc (-16) 16) ∧
      (∀ x ∈ Icc (-1:ℝ) 1, sOf x ∈ Icc (-16) 16 ∧
        u (sOf x) 0 = x ∧ 16*u (sOf x) 1 = Cubic.f x) ∧
      ∃ l r h k, sOf l < sOf r ∧
        Fold Cubic.f (-1) (-1/3) l h ∧ Fold (fun x => -Cubic.f x) (1/3) 1 r k ∧
        ∀ x : ℝ, deriv Cubic.f x = 0 ↔ x = l ∨ x = r := by
  obtain ⟨u,c⟩ := stitch accepted
  have ct := c.cont
  have rt := c.root
  have inj := c.inj
  rw [lo,ending] at ct rt inj
  have l : (![(-1:ℝ),0] : Vec 2) ∈ inBox p0 := by
    rw [inBox,mem_closedBall,dist_pi_le_iff (show 0 ≤ dec p0.d.r by norm_num [p0,dec,D])]
    intro i
    fin_cases i <;> norm_num [Real.dist_eq,Cert.center,dec,p0,D,abs_le]
  have r : (![(1:ℝ),0] : Vec 2) ∈ inBox p15 := by
    rw [inBox,mem_closedBall,dist_pi_le_iff (show 0 ≤ dec p15.d.r by norm_num [p15,dec,D])]
    intro i
    fin_cases i <;> norm_num [Real.dist_eq,Cert.center,dec,p15,D,abs_le]
  have left : u (-16) = ![-1,0] := by
    symm
    apply (((c.parts p0 (List.mem_cons_self ..)).1.2 _ (by norm_num [span,p0,dec,D])).2.2 _ l)
    funext i
    fin_cases i <;> norm_num [sys,G,cubic,Code.real,Formula.eval,target,Formula.axis,show Fin.last 1 = (1 : Fin 2) from rfl]
  have right : u 16 = ![1,0] := by
    symm
    apply (((c.parts p15 (by simp [rest])).1.2 _ (by norm_num [span,p15,dec,D])).2.2 _ r)
    funext i
    fin_cases i <;> norm_num [sys,G,cubic,Code.real,Formula.eval,target,Formula.axis,show Fin.last 1 = (1 : Fin 2) from rfl]
  refine ⟨u,c,inj,?_,?_⟩
  · intro x hx
    have cv : ContinuousOn (fun t => u t 0) (Icc (-16) 16) :=
      (continuous_apply 0).comp_continuousOn ct
    obtain ⟨s,hs,e⟩ := intermediate_value_Icc (by norm_num : (-16:ℝ) ≤ 16) cv
      (show x ∈ Icc (u (-16) 0) (u 16 0) by simpa [left,right] using hx)
    have a := rel (rt s hs)
    change u s 0 = x at e
    rw [e] at a
    rw [a.2]
    exact ⟨hs,e,a.1⟩
  · obtain ⟨_,a,b,h,k,_,fa,fb,crit,_⟩ := Cubic.throughBoth
    obtain ⟨al,ar⟩ := fa.inside
    obtain ⟨bl,br⟩ := fb.inside
    exact ⟨a,b,h,k,orient ⟨al.le,by linarith⟩ ⟨by linarith,br.le⟩ (by linarith),fa,fb,crit⟩
end
end LeanCAP.PAL.CubicData
