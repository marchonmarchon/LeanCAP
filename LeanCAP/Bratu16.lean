import LeanCAP.Peak
open Set
noncomputable section
namespace LeanCAP.B16
abbrev Grid := Fin 16 → ℝ
def pad (u : Grid) (i : ℕ) := if h : 0 < i ∧ i ≤ 16 then u ⟨i-1,by omega⟩ else 0
def profile (a p : ℝ) : Grid := fun i => (shoot a p (i.val+1)).u
def states (lam : ℝ) := {u : Grid | u 0 ∈ I ∧ Interior lam (pad u)}

theorem first (a p : ℝ) : profile a p 0 = a := rfl

theorem classify (p : ℝ) : states (289*p) = (fun x => profile x p) '' roots p := by
  ext u
  constructor
  · rintro ⟨h,e⟩
    have k (i) (hi : i ≤ 17) : pad u i = (shoot (u 0) p i).u := unique e i hi
    refine ⟨u 0,⟨h,(k 17 le_rfl).symm.trans (by simp [pad])⟩,?_⟩
    funext i
    exact (k (i.val+1) (by omega)).symm.trans (by simp [pad,show i.val+1 ≤ 16 by omega])
  · rintro ⟨a,⟨ha,z⟩,rfl⟩
    have eq (i : ℕ) (hi : i ≤ 17) : pad (profile a p) i = (shoot a p i).u := by
      by_cases t : 0 < i ∧ i ≤ 16
      · simp only [pad,dif_pos t,profile,Nat.sub_add_cancel t.1]
      · rw [pad,dif_neg t]
        rcases (show i = 0 ∨ i = 17 by omega) with rfl|rfl
        · rfl
        · exact z.symm
    refine ⟨ha,by simp [pad],?_⟩
    intro i hi
    rw [eq _ (by omega),eq i (by omega),eq (i+2) (by omega)]
    exact (stencil a p).2 i hi

/-- State counts in an explicit first-node window. The normalized parameter is λ/289. -/
theorem fold :
    ∃ c p, c ∈ Ioo (A-δ) (A+δ) ∧ p ∈ Ioo (P-ε) (P+ε) ∧
      3.50749837851076177708 < 289*p ∧ 289*p < 3.50749837851076177715 ∧
      R c p = 0 ∧ V c p = 0 ∧ W c p ≤ -20 ∧ Z c p ≤ -100 ∧
      states (289*p) = {profile c p} ∧
      (∀ q ∈ J, p < q → states (289*q) = ∅) ∧
      (∀ q ∈ J, q < p → ∃ u v, u ≠ v ∧ states (289*q) = {u,v}) := by
  obtain ⟨c,p,hc,hp,z,v,w,t,top⟩ := critical
  have ci : c ∈ I := Ioo_subset_Icc_self hc
  have pi : p ∈ J := Ioo_subset_Icc_self hp
  have pp : P-ε < p ∧ p < P+ε := hp
  norm_num [P,ε,pn,den] at pp
  refine ⟨c,p,hc,hp,by linarith,by linarith,z,v,w,t,?_,?_,?_⟩
  · have e : roots p = {c} := by
      ext x
      rw [mem_singleton_iff]
      constructor
      · rintro ⟨hx,h⟩
        by_contra ne
        have k := upper (da p) (daa p) (fun a ha => (rectangle ha pi).1.2) ci x hx
        rw [z,v,h] at k
        linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · rintro rfl; exact ⟨ci,z⟩
    rw [classify,e,image_singleton]
  · intro q hq lt
    have e : roots q = ∅ := eq_empty_of_forall_notMem fun x hx =>
      lt.not_ge (top x hx.1 q hq hx.2.ge)
    rw [classify,e,image_empty]
  · intro q hq lt
    obtain ⟨a,b,h,k,e⟩ := two hc pi z hq lt
    refine ⟨profile a q,profile b q,fun eq => (h.trans k).ne (congrFun eq 0),?_⟩
    rw [classify,e,image_insert_eq,image_singleton]
end LeanCAP.B16
