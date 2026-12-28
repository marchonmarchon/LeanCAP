import LeanCAP.Concave
open Set Filter Topology
noncomputable section
namespace LeanCAP.B16
def feasible := (I ×ˢ J) ∩ {z : ℝ × ℝ | 0 ≤ R z.1 z.2}

theorem low : 0 < R A (P-ε) := by
  have h : P-ε ∈ J := ⟨le_rfl,by unfold ε; linarith⟩
  have k := (fall A Aint h Pint Pint.1).1
  unfold ε at k ⊢
  linarith [(abs_le.mp centerBound.1).1]

theorem critical :
    ∃ c p, c ∈ Ioo (A-δ) (A+δ) ∧ p ∈ Ioo (P-ε) (P+ε) ∧
      R c p = 0 ∧ V c p = 0 ∧ W c p ≤ -20 ∧ Z c p ≤ -100 ∧
      ∀ x ∈ I, ∀ y ∈ J, 0 ≤ R x y → y ≤ p := by
  have cp : IsCompact feasible := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuousU 17))
  have h : (A,P-ε) ∈ feasible :=
    ⟨⟨Aint,le_rfl,by change P-ε ≤ P+ε; unfold ε; linarith⟩,low.le⟩
  obtain ⟨⟨c,p⟩,⟨⟨hc,hp⟩,hr⟩,maxi⟩ := cp.exists_isMaxOn ⟨_,h⟩ continuous_snd.continuousOn
  change c ∈ I at hc
  change p ∈ J at hp
  change 0 ≤ R c p at hr
  obtain ⟨inter,pu⟩ := edges hc hp hr
  have bound (x) (hx : x ∈ I) (y) (hy : y ∈ J) (e : 0 ≤ R x y) : y ≤ p :=
    maxi (show (x,y) ∈ feasible from ⟨⟨hx,hy⟩,e⟩)
  have nonpos (x) (hx : x ∈ I) : R x p ≤ 0 := by
    by_contra! e
    have ev := (dp x p).continuousAt.eventually (lt_mem_nhds e)
    have near : ∀ᶠ y in 𝓝[>] p, y ∈ Ioo p (P+ε) := Ioo_mem_nhdsGT pu
    obtain ⟨y,⟨hy,hg⟩,ht⟩ := (near.and (ev.filter_mono nhdsWithin_le_nhds)).exists
    exact hy.not_ge (bound x hx y ⟨hp.1.trans hy.le,hg.le⟩ ht.le)
  have z := le_antisymm (nonpos c hc) hr
  have ml : IsLocalMax (fun t => R t p) c := by
    filter_upwards [Icc_mem_nhds inter.1 inter.2] with t ht
    exact (nonpos t ht).trans_eq z.symm
  have pl : P-ε < p := lt_of_le_of_ne hp.1 (by
    intro e; have u := nonpos A Aint; rw [← e] at u; exact low.not_ge u)
  exact ⟨c,p,inter,⟨pl,pu⟩,z,ml.hasDerivAt_eq_zero (da p c),
    (rectangle hc hp).1.2,(rectangle hc hp).2.2,bound⟩

theorem noThree {a b c p : ℝ} (hp : p ∈ J) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (ab : a < b) (bc : b < c) (za : R a p = 0) (zb : R b p = 0) (zc : R c p = 0) : False := by
  have k := upper (da p) (daa p) (fun t ht => (rectangle ht hp).1.2) hb
  rcases le_total 0 (V b p) with h|h
  · linarith [k a ha,mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr ab.le),
      sq_pos_of_ne_zero (sub_ne_zero.mpr ab.ne)]
  · linarith [k c hc,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr bc.le),
      sq_pos_of_ne_zero (sub_ne_zero.mpr bc.ne')]

def roots (p : ℝ) := {x | x ∈ I ∧ R x p = 0}

theorem two {c p q : ℝ} (hc : c ∈ Ioo (A-δ) (A+δ)) (hp : p ∈ J)
    (z : R c p = 0) (hq : q ∈ J) (lt : q < p) :
    ∃ a b, a < c ∧ c < b ∧ roots q = {a,b} := by
  have ci : c ∈ I := Ioo_subset_Icc_self hc
  have pos : 0 < R c q := by linarith [(fall c ci hq hp lt.le).1]
  have l : A-δ ∈ I := ⟨le_rfl,hc.1.le.trans hc.2.le⟩
  have r : A+δ ∈ I := ⟨l.2,le_rfl⟩
  have lo : R (A-δ) q < 0 := lt_of_not_ge (fun t => lt_irrefl _ (edges l hq t).1.1)
  have hi : R (A+δ) q < 0 := lt_of_not_ge (fun t => lt_irrefl _ (edges r hq t).1.2)
  have ct : Continuous (fun x => R x q) := continuous_iff_continuousAt.mpr
    (fun x => (da q x).continuousAt)
  obtain ⟨a,ha,za⟩ := intermediate_value_Icc hc.1.le ct.continuousOn
    (show (0:ℝ) ∈ Icc (R (A-δ) q) (R c q) from ⟨lo.le,pos.le⟩)
  obtain ⟨b,hb,zb⟩ := intermediate_value_Icc' hc.2.le ct.continuousOn
    (show (0:ℝ) ∈ Icc (R (A+δ) q) (R c q) from ⟨hi.le,pos.le⟩)
  have ac := lt_of_le_of_ne ha.2 (by rintro rfl; exact pos.ne za.symm)
  have cb := lt_of_le_of_ne hb.1 (by rintro rfl; exact pos.ne zb.symm)
  have ia : a ∈ I := ⟨ha.1,ac.le.trans ci.2⟩
  have ib : b ∈ I := ⟨ci.1.trans cb.le,hb.2⟩
  have ab := ac.trans cb
  refine ⟨a,b,ac,cb,?_⟩
  ext x
  rw [mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨ix,zx⟩
    rcases lt_trichotomy x a with h|h|h
    · exact (noThree hq ix ia ib h ab zx za zb).elim
    · exact .inl h
    rcases lt_trichotomy x b with k|k|k
    · exact (noThree hq ia ix ib h k za zx zb).elim
    · exact .inr k
    · exact (noThree hq ia ib ix ab k za zb zx).elim
  · rintro (rfl|rfl)
    · exact ⟨ia,za⟩
    · exact ⟨ib,zb⟩
end LeanCAP.B16
