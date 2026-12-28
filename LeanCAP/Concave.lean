import LeanCAP.Transport
open Set Filter Topology
noncomputable section
namespace LeanCAP.B16
theorem ant {a b : ℝ} {f g : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x)
    (h : ∀ x ∈ Icc a b, g x ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x _ => (df x).continuousAt.continuousWithinAt)
    (fun x _ => (df x).differentiableAt.differentiableWithinAt)
    (fun x hx => (df x).deriv.trans_le (h x (interior_subset hx)))

theorem upper {a b c : ℝ} {f g j : ℝ → ℝ}
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (j x) x)
    (h : ∀ x ∈ Icc a b, j x ≤ -20) (hc : c ∈ Icc a b) (x) (hx : x ∈ Icc a b) :
    f x ≤ f c + g c*(x-c)-10*(x-c)^2 := by
  let d := fun t => g t - g c + 20*(t-c)
  have dd (t) : HasDerivAt d (j t + 20) t := by
    simpa [d,Pi.add_def] using ((dg t).sub_const (g c)).add (((hasDerivAt_id' t).sub_const c).const_mul 20)
  have neg := ant dd (a:=a) (b:=b) (by intro t ht; linarith [h t ht])
  let r := fun t => f t - g c*(t-c) + 10*(t-c)^2
  have dr (t) : HasDerivAt r (d t) t := by
    have p := (hasDerivAt_id' t).sub_const c
    convert ((df t).sub (p.const_mul (g c))).add ((p.pow 2).const_mul 10) using 1
    simp [d]; ring
  have z : d c = 0 := by simp [d]
  have e : r x ≤ r c := by
    rcases le_total c x with e|e
    · exact ant dr (a:=c) (b:=b) (fun t ht =>
        (neg hc ⟨hc.1.trans ht.1,ht.2⟩ ht.1).trans_eq z) ⟨le_rfl,hc.2⟩ ⟨e,hx.2⟩ e
    · have k := ant (f:=fun t => -r t) (g:=fun t => -d t) (a:=a) (b:=c)
        (fun t => (dr t).neg) (fun t ht => neg_nonpos.mpr
          (z.symm.trans_le (neg ⟨ht.1,ht.2.trans hc.2⟩ hc ht.2)))
      exact neg_le_neg_iff.mp (k ⟨hx.1,e⟩ ⟨hc.1,le_rfl⟩ e)
  simp [r] at e
  linarith

theorem da (p x : ℝ) : HasDerivAt (fun t => R t p) (V x p) x := (derivatives x p 17).1
theorem daa (p x : ℝ) : HasDerivAt (fun t => V t p) (W x p) x := (derivatives x p 17).2.1
theorem dp (x t : ℝ) : HasDerivAt (R x) (Z x t) t := (derivatives x t 17).2.2
theorem Aint : A ∈ I := by unfold I δ; constructor <;> linarith
theorem Pint : P ∈ J := by unfold J ε; constructor <;> linarith

theorem fall (x : ℝ) (hx : x ∈ I) {p q : ℝ} (hp : p ∈ J) (hq : q ∈ J) (le : p ≤ q) :
    100*(q-p) ≤ R x p - R x q ∧ R x p - R x q ≤ 200*(q-p) := by
  rcases le.eq_or_lt with e|e
  · rw [e]; simp
  have sub : Icc p q ⊆ J := Icc_subset_Icc hp.1 hq.2
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (R x) (Z x) e
    (fun t _ => (dp x t).continuousAt.continuousWithinAt) (fun t _ => dp x t)
  have h := (rectangle hx (sub (Ioo_subset_Icc_self ht))).2
  have l := (le_div_iff₀ (sub_pos.mpr e)).mp (h.1.trans_eq eq)
  have u := (div_le_iff₀ (sub_pos.mpr e)).mp (eq.symm.trans_le h.2)
  constructor <;> linarith

theorem parabola (x) (hx : x ∈ I) :
    R x P ≤ 1/10^24 - 10*(x-A)^2 := by
  have k := upper (da P) (daa P) (fun t ht => (rectangle ht Pint).1.2) Aint x hx
  have y : |x-A| ≤ 1/10^10 := by
    have t : A-δ ≤ x ∧ x ≤ A+δ := hx
    rw [abs_le]; unfold δ at t; constructor <;> linarith
  have t := mul_le_mul centerBound.2 y (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at t
  linarith [(abs_le.mp centerBound.1).2,(abs_le.mp t).2]

theorem edges {x p : ℝ} (hx : x ∈ I) (hp : p ∈ J) (h : 0 ≤ R x p) :
    x ∈ Ioo (A-δ) (A+δ) ∧ p < P+ε := by
  have w := parabola x hx
  have t : R x p ≤ R x P + 200*ε := by
    rcases le_total p P with e|e
    · linarith [(fall x hx hp Pint e).2,hp.1]
    · linarith [(fall x hx Pint hp e).1,show 0 < ε by unfold ε; norm_num]
  have f : p < P+ε := by
    by_contra! n
    have l := (fall x hx Pint hp (by unfold ε at n; linarith)).1
    unfold ε at n
    linarith [sq_nonneg (x-A)]
  unfold ε at t
  refine ⟨⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,f⟩
  · rintro rfl; unfold δ at *; linarith
  · rintro rfl; unfold δ at *; linarith
end LeanCAP.B16
