import LeanCAP.CheckSystem
import LeanCAP.Box
namespace LeanCAP.Cert
open Fixed Sparse Metric
variable {n : ℕ}
noncomputable section
def dec (a : ℤ) : ℝ := a/D
def center (d : Data n) : Vec n := fun i => dec (d.c i)
def sys (F : Sys n) (x : Vec n) : Vec n := fun i => (F i).real.eval x
def mat (d : Data n) : Vec n →L[ℝ] Vec n :=
  ContinuousLinearMap.pi (fun i => ∑ k : Fin n, dec (d.B i k) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k))

theorem mat_apply (d : Data n) (x : Vec n) (i : Fin n) :
    mat d x i = ∑ k, dec (d.B i k)*x k := by
  simp [mat,ContinuousLinearMap.sum_apply]

theorem all_true {f : Fin n → Bool} (h : allF f = true) (i : Fin n) : f i = true :=
  List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem exact_ok (a : ℤ) : Holds (exactD a) (dec a) := ⟨le_rfl,le_rfl⟩

theorem sum_ok {f : Fin n → Box} {x : Vec n} (h : ∀ i, Holds (f i) (x i)) :
    Holds (sumB f) (∑ i, x i) := by
  induction n with
  | zero => simpa [sumB] using pt 0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    unfold sumB
    rw [List.ofFn_succ,List.foldr_cons]
    exact (h 0).add (ih (f := fun i => f i.succ) (x := fun i => x i.succ) fun i => h _)

theorem dot_ok {b : Fin n → ℤ} {x : Vec n} {a : Fin n → Option Box}
    (h : ∀ i, Holds ((a i).getD (point 0)) (x i)) :
    Holds (dot b a) (∑ i, dec (b i)*x i) := by
  apply sum_ok
  intro i
  dsimp
  split
  · rename_i hz
    simp only [Bool.and_eq_true,beq_iff_eq] at hz
    have hx := h i
    simp [Holds,val,Interval.Has,hz.1,hz.2] at hx
    rw [le_antisymm hx.2 hx.1,mul_zero]
    simpa using pt 0
  · exact (exact_ok _).mul (h i)

theorem mag_ok {a : Box} {x : ℝ} (h : Holds a x) : |x| ≤ dec (mag a) := by
  unfold dec mag
  rw [Int.cast_max,Int.cast_neg,← max_div_div_right dp.le,neg_div,abs_le]
  constructor
  · have u := neg_le_neg (le_max_left (-((a.l:ℝ)/D)) ((a.h:ℝ)/D))
    rw [neg_neg] at u
    exact u.trans h.1
  · exact h.2.trans (le_max_right _ _)

theorem wide_ok {d : Data n} {x : Vec n} (hx : x ∈ closedBall (center d) (dec d.r))
    (i : Fin n) : Holds (wide d i) (x i) := by
  have h := (dist_le_pi_dist x (center d) i).trans (mem_closedBall.mp hx)
  rw [Real.dist_eq,abs_le] at h
  simp only [Holds,val,Interval.Has,wide,Int.cast_add,Int.cast_sub,add_div,sub_div]
  unfold center dec at h
  constructor <;> linarith

theorem box_ok {f : Code n} {b : Fin n → Box} {x : Vec n}
    (h : ∀ i, Holds (b i) (x i)) (v : (f.box b).isSome = true) :
    Holds ((f.box b).getD (point 0)) (f.real.eval x) := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp v
  rw [ha]
  exact f.sound h ha

theorem jac_ok {f : Code n} {d : Data n} {x : Vec n} (hx : x ∈ closedBall (center d) (dec d.r))
    (j : Fin n) (v : (jac f d j).isSome = true) :
    Holds ((jac f d j).getD (point 0)) (fderiv ℝ f.real.eval x (Formula.axis j)) := by
  unfold jac at *
  by_cases jj : j ∈ f.deps <;> simp only [jj,if_true,if_false] at v ⊢
  · rw [← Formula.deriv,← Code.real_partial]
    exact box_ok (f := f.partialAt j) (b := wide d) (x := x) (wide_ok hx) v
  · have h := jj
    rw [f.omitted j h]
    simpa using pt 0
end
end LeanCAP.Cert
