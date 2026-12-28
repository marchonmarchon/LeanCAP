import LeanCAP.Adaptive
open Set Metric
noncomputable section
namespace LeanCAP.Implicit
abbrev Plane := ℝ × ℝ
def X := ContinuousLinearMap.fst ℝ ℝ ℝ
def Y := ContinuousLinearMap.snd ℝ ℝ ℝ
def eqn (f : ℝ → ℝ) (z : Plane) := f z.1 + f z.2 - 2*f 1
def axis (flip : Bool) := if flip then Y else X
def pre (flip : Bool) (m : ℝ) : Plane →L[ℝ] Plane :=
  if flip then (m • X - Y).prod Y else Y.prod (m • X - Y)
def g (f : ℝ → ℝ) (m t : ℝ) := t - m * f t
def center (_ : ℝ) : Plane := (1,1)

structure Check (f : ℝ → ℝ) (m r h q : ℝ) : Prop where
  nz : m ≠ 0
  rad : 0 < r
  width : 0 < h
  nn : 0 ≤ q
  small : q < 1
  slack : h < (1-q)*r
  diff : ∀ x ∈ Icc (1-r) (1+r), DifferentiableAt ℝ (g f m) x
  bound : ∀ x ∈ Icc (1-r) (1+r), ‖deriv (g f m) x‖ ≤ q/2

variable {f : ℝ → ℝ} {m r h q : ℝ}

theorem correction (flip : Bool) (s : ℝ) (z : Plane) :
    step (eqn f) (axis flip) (pre flip m) s z =
      let v := g f m z.1 + g f m z.2 - s + m*(2*f 1)
      if flip then (v,s) else (s,v) := by
  cases flip <;> ext <;> simp [step,eqn,axis,pre,X,Y,g] <;> ring

def Check.tube (C : Check f m r h q) (flip : Bool) :
    Tube (eqn f) (axis flip) center (Icc (1-h) 1) r where
  A := pre flip m
  inj := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    cases flip <;> simp [pre,X,Y] at e <;> simp only [Prod.mk.injEq]
    · obtain ⟨rfl,t⟩ := e
      exact ⟨mul_left_cancel₀ C.nz (sub_left_inj.mp t),rfl⟩
    · obtain ⟨t,rfl⟩ := e
      exact ⟨mul_left_cancel₀ C.nz (sub_left_inj.mp t),rfl⟩
  pred := continuousOn_const
  radius := C.rad
  q := ⟨q,C.nn⟩
  small := C.small
  residual := by
    intro s hs
    rw [correction,Prod.dist_eq,NNReal.coe_mk]
    cases flip <;> simp only [center,g,Bool.false_eq_true,if_false,if_true,Real.dist_eq]
      <;> apply max_lt <;> rw [abs_lt] <;> constructor <;> linarith [C.slack,hs.1,hs.2]
  contract := by
    intro s _
    have box (z : Plane) (hz : z ∈ closedBall (center s) r) :
        z.1 ∈ Icc (1-r) (1+r) ∧ z.2 ∈ Icc (1-r) (1+r) := by
      simp only [mem_closedBall,center,Prod.dist_eq,max_le_iff,Real.dist_eq,abs_le] at hz
      simp only [mem_Icc]; constructor <;> constructor <;> linarith
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have a := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le C.diff C.bound
      (box y hy).1 (box x hx).1
    have b := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le C.diff C.bound
      (box y hy).2 (box x hx).2
    simp only [Real.norm_eq_abs] at a b
    have u : |x.1-y.1| ≤ dist x y := by rw [← Real.dist_eq,Prod.dist_eq]; exact le_max_left _ _
    have v : |x.2-y.2| ≤ dist x y := by rw [← Real.dist_eq,Prod.dist_eq]; exact le_max_right _ _
    have t : |(g f m x.1 + g f m x.2 - s + m*(2*f 1)) -
        (g f m y.1 + g f m y.2 - s + m*(2*f 1))| ≤ q*dist x y := by
      rw [abs_le] at a b ⊢
      constructor <;> linarith [mul_le_mul_of_nonneg_left u C.nn,mul_le_mul_of_nonneg_left v C.nn]
    rw [correction,correction,Prod.dist_eq,NNReal.coe_mk]
    cases flip <;> simp only [Bool.false_eq_true,if_false,if_true,dist_self,Real.dist_eq]
      <;> apply max_le <;> first | exact t | exact mul_nonneg C.nn dist_nonneg

/-- The chart with the smaller coordinate is used on each side. -/
def Trace (f : ℝ → ℝ) (r h j : ℝ) : Prop :=
  ∃ A : Arc (eqn f) (1-h) (1+j), A.path 1 = (1,1) ∧
    (∀ t ∈ Icc (1-h) 1, (A.path t).1 = t ∧ 1 ≤ (A.path t).2) ∧
    (∀ t ∈ Icc 1 (1+j), (A.path t).2 = 2-t ∧ 1 ≤ (A.path t).1) ∧
    (∀ t ∈ Icc (1-h) (1+j), dist (A.path t) (1,1) < r) ∧
    InjOn A.path (Icc (1-h) (1+j))

theorem Check.run {n j p : ℝ} (C : Check f m r h q) (D : Check f n r j p)
    (mono : StrictMonoOn f (Icc (1-r) (1+r))) : Trace f r h j := by
  obtain ⟨A⟩ := (C.tube false).validate
  obtain ⟨B⟩ := (D.tube true).validate
  have ab : 1-h ≤ 1 := by linarith [C.width]
  have bc : 1 ≤ 1+j := by linarith [D.width]
  have eq : A.path 1 = (1,1) := by
    symm
    apply A.unique _ ⟨ab,le_rfl⟩ _ (mem_closedBall_self C.rad.le)
    exact ⟨by simp [eqn,center]; ring,rfl⟩
  have span (t) (ht : t ∈ Icc 1 (1+j)) : axis true (A.arc.path 1) + (-1)*(t-1) ∈ Icc (1-j) 1 := by
    change (A.path 1).2 + _ ∈ _
    rw [eq]
    simp only [mem_Icc]; constructor <;> linarith [ht.1,ht.2]
  obtain ⟨U,l,g',inj⟩ := A.arc.switch B ab bc (-1) (by norm_num) span (by
    change dist (A.path 1) (1,1) ≤ r
    rw [eq,dist_self]; exact C.rad.le)
  have left (t) (ht : t ∈ Icc (1-h) 1) : U.path t = A.path t := l ht
  have right (t) (ht : t ∈ Icc 1 (1+j)) : U.path t = B.path (2-t) := by
    rw [g' ht]
    change B.path ((A.path 1).2 + -1*(t-1)) = _
    rw [eq]; congr 1; ring
  have idx (t) (ht : t ∈ Icc 1 (1+j)) : 2-t ∈ Icc (1-j) 1 :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have box (t) (ht : t ∈ Icc (1-h) (1+j)) : dist (U.path t) (1,1) < r := by
    rcases le_total t 1 with e|e
    · rw [left t ⟨ht.1,e⟩]; exact A.inside _ ⟨ht.1,e⟩
    · rw [right t ⟨e,ht.2⟩]; exact B.inside _ (idx t ⟨e,ht.2⟩)
  have order (t) (ht : t ∈ Icc (1-h) (1+j)) :
      ¬ ((U.path t).1 < 1 ∧ (U.path t).2 < 1) := by
    have k := box t ht
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt] at k
    have o : (1:ℝ) ∈ Icc (1-r) (1+r) := ⟨by linarith [C.rad], by linarith [C.rad]⟩
    have z := U.root t ht
    unfold eqn at z
    rintro ⟨i,j'⟩
    linarith [mono ⟨by linarith,by linarith⟩ o i,mono ⟨by linarith,by linarith⟩ o j']
  have at1 : U.path 1 = (1,1) := (left 1 ⟨ab,le_rfl⟩).trans eq
  have lx (t) (ht : t ∈ Icc (1-h) 1) : (U.path t).1 = t := by
    rw [left t ht]; exact (A.root t ht).2
  have ry (t) (ht : t ∈ Icc 1 (1+j)) : (U.path t).2 = 2-t := by
    rw [right t ht]; exact (B.root _ (idx t ht)).2
  have rx (t) (ht : t ∈ Icc 1 (1+j)) : 1 ≤ (U.path t).1 := by
    rcases ht.1.eq_or_lt with e|e
    · subst t; rw [at1]
    · exact le_of_not_gt fun a => order t ⟨ab.trans ht.1,ht.2⟩ ⟨a,by rw [ry t ht]; linarith⟩
  refine ⟨U,at1,?_,fun t ht => ⟨ry t ht,rx t ht⟩,box,?_⟩
  · intro t ht
    refine ⟨lx t ht,?_⟩
    rcases ht.2.eq_or_lt with e|e
    · subst t; rw [at1]
    · exact le_of_not_gt fun a => order t ⟨ht.1,ht.2.trans bc⟩ ⟨by rw [lx t ht]; exact e,a⟩
  · intro t ht s hs same
    have k := congrArg Prod.fst same
    rcases lt_or_ge t 1 with u|u <;> rcases lt_or_ge s 1 with v|v
    · exact (lx t ⟨ht.1,u.le⟩).symm.trans (k.trans (lx s ⟨hs.1,v.le⟩))
    · linarith [lx t ⟨ht.1,u.le⟩,rx s ⟨v,hs.2⟩]
    · linarith [lx s ⟨hs.1,v.le⟩,rx t ⟨u,ht.2⟩]
    · exact inj ⟨u,ht.2⟩ ⟨v,hs.2⟩ same
end LeanCAP.Implicit
