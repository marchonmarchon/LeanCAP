import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace LeanCAP.Classification
open Set

def regimes (S : ℝ → Set α) (l u : ℝ) : Prop :=
  l < u ∧ ∀ p, (p < l → (S p).encard = 1) ∧
    (p = l → (S p).encard = 2) ∧
    (l < p → p < u → (S p).encard = 3) ∧
    (p = u → (S p).encard = 2) ∧
    (u < p → (S p).encard = 1)

theorem singleCount {s : Set ℝ} (P : Prop) [Decidable P]
    (h : s.Nonempty ↔ P) (hu : s.Subsingleton) :
    s.encard = if P then 1 else 0 := by
  split
  · rename_i hp
    obtain ⟨x,hx⟩ := h.mpr hp
    apply encard_eq_one.mpr
    refine ⟨x, ?_⟩
    ext z
    rw [mem_singleton_iff]
    exact ⟨fun hz => hu hz hx, fun e => e.symm ▸ hx⟩
  · rename_i hp
    exact encard_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt h.mp hp))

/-- Count the three disjoint pieces. Only the middle piece owns the endpoints. -/
theorem threePieces {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : Continuous f)
    (left : StrictAntiOn f (Iic 0)) (mid : StrictMonoOn f (Icc 0 c))
    (right : StrictAntiOn f (Ici c))
    (high : ∀ p, ∃ a, a ≤ 0 ∧ p ≤ f a)
    (low : ∀ p, ∃ a, c ≤ a ∧ f a ≤ p) :
    regimes (fun p => {x | f x = p}) (f 0) (f c) := by
  have order := mid (left_mem_Icc.mpr hc.le) (right_mem_Icc.mpr hc.le) hc
  refine ⟨order, fun p => ?_⟩
  let L := {x | x < 0 ∧ f x = p}
  let M := {x | x ∈ Icc 0 c ∧ f x = p}
  let R := {x | c < x ∧ f x = p}
  have l : L.encard = if f 0 < p then 1 else 0 := by
    apply singleCount
    · constructor
      · rintro ⟨x,hx,he⟩
        exact he ▸ left hx.le (mem_Iic.mpr le_rfl) hx
      · intro h
        obtain ⟨a,ha,hp⟩ := high p
        obtain ⟨x,hx,he⟩ := intermediate_value_Icc' ha hf.continuousOn
          (show p ∈ Icc (f 0) (f a) from ⟨h.le,hp⟩)
        exact ⟨x,lt_of_le_of_ne hx.2 (fun e => h.ne (e ▸ he)),he⟩
    · exact fun _ hx _ hy => left.injOn hx.1.le hy.1.le (hx.2.trans hy.2.symm)
  have m : M.encard = if f 0 ≤ p ∧ p ≤ f c then 1 else 0 := by
    apply singleCount
    · constructor
      · rintro ⟨x,hx,he⟩
        rw [← he]
        exact ⟨mid.monotoneOn (left_mem_Icc.mpr hc.le) hx hx.1,
          mid.monotoneOn hx (right_mem_Icc.mpr hc.le) hx.2⟩
      · exact fun h => intermediate_value_Icc hc.le hf.continuousOn
          (show p ∈ Icc (f 0) (f c) from h)
    · exact fun _ hx _ hy => mid.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  have r : R.encard = if p < f c then 1 else 0 := by
    apply singleCount
    · constructor
      · rintro ⟨x,hx,he⟩
        rw [← he]
        exact right (mem_Ici.mpr le_rfl) hx.le hx
      · intro h
        obtain ⟨a,ha,hp⟩ := low p
        obtain ⟨x,hx,he⟩ := intermediate_value_Icc' ha hf.continuousOn
          (show p ∈ Icc (f a) (f c) from ⟨hp,h.le⟩)
        exact ⟨x,lt_of_le_of_ne hx.1 (fun e => h.ne (he.symm.trans (congrArg f e.symm))),he⟩
    · exact fun _ hx _ hy => right.injOn hx.1.le hy.1.le (hx.2.trans hy.2.symm)
  have d : Disjoint L M := disjoint_left.mpr fun _ hl hm => hl.1.not_ge hm.1.1
  have e : Disjoint (L ∪ M) R := by
    apply disjoint_left.mpr
    rintro x (hl|hm) hr
    · exact hl.1.not_ge (hc.trans hr.1).le
    · exact hr.1.not_ge hm.1.2
  have all : {x | f x = p} = L ∪ M ∪ R := by
    ext x
    constructor
    · intro h
      rcases lt_or_ge x 0 with a|a
      · exact Or.inl (Or.inl ⟨a,h⟩)
      rcases le_or_gt x c with b|b
      · exact Or.inl (Or.inr ⟨⟨a,b⟩,h⟩)
      exact Or.inr ⟨b,h⟩
    · rintro ((a|a)|a) <;> exact a.2
  simp only [all, encard_union_eq e, encard_union_eq d, l, m, r]
  refine ⟨fun h => ?_, fun h => ?_, fun a b => ?_, fun h => ?_, fun h => ?_⟩
  · norm_num [h.not_ge,h.asymm,h.trans order]
  · norm_num [h,order,order.le]
  · norm_num [a,b,a.le,b.le]
  · norm_num [h,order,order.le]
  · norm_num [h.not_ge,h.asymm,order.trans h]
end LeanCAP.Classification

namespace LeanCAP.Classification
open Set
variable {A b c x y : ℝ}

def states (A b p : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 * (1 + |z.1 - z.2|) = A ∧ z.2 * (b + |z.1 - z.2|) = p}

noncomputable def temp (A q : ℝ) := A / (1 + |q|)
noncomputable def flow (A b q : ℝ) := (temp A q - q) * (b + |q|)
noncomputable def recover (A q : ℝ) := (temp A q, temp A q - q)
def peakEq (b q : ℝ) := (b + 2*q)*(1+q)^2

theorem difference (A q : ℝ) : (recover A q).1 - (recover A q).2 = q := by
  simp [recover]

theorem reduction (A b p : ℝ) :
    states A b p = recover A '' {q | flow A b q = p} := by
  ext z
  constructor
  · rintro ⟨h,k⟩
    have he : z.1 = temp A (z.1-z.2) := (eq_div_iff (by positivity : 1+|z.1-z.2| ≠ 0)).mpr h
    refine ⟨z.1-z.2, ?_, ?_⟩
    · change flow _ _ _ = _
      simpa [flow, ← he] using k
    · simp [recover, ← he]
  · rintro ⟨q,h,rfl⟩
    change _ * (1 + |(recover A q).1 - (recover A q).2|) = A ∧
      _ * (b + |(recover A q).1 - (recover A q).2|) = p
    rw [difference]
    exact ⟨div_mul_cancel₀ A (by positivity : 1+|q| ≠ 0),h⟩

theorem countTransfer (A b p : ℝ) :
    (states A b p).encard = {q | flow A b q = p}.encard := by
  have inj : Function.Injective (recover A) :=
    Function.LeftInverse.injective (g := fun z : ℝ × ℝ => z.1-z.2) (difference A)
  rw [reduction, inj.encard_image]

theorem posDiff (A b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (flow A b y - flow A b x)*((1+x)*(1+y)) =
    (y-x)*(A*(1-b)-(b+x+y)*(1+x)*(1+y)) := by
  unfold flow temp
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  field_simp
  ring

theorem negBranch (hk : 0 < A*(1-b)) (hb : 0 < b) :
    StrictAntiOn (flow A b) (Iic 0) := by
  intro x hx y hy h
  change x ≤ 0 at hx
  change y ≤ 0 at hy
  have diff : (flow A b x-flow A b y)*((1-x)*(1-y)) =
      (y-x)*(A*(1-b)+(b-x-y)*(1-x)*(1-y)) := by
    unfold flow temp
    simp only [abs_of_nonpos hx, abs_of_nonpos hy, ← sub_eq_add_neg]
    have u : 0 < 1-x := by linarith
    have v : 0 < 1-y := by linarith
    field_simp
    ring
  have u : 0 < 1-x := by linarith
  have v : 0 < 1-y := by linarith
  have w : 0 < b-x-y := by linarith
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (mul_pos u v).le
  rw [diff]
  exact mul_pos (sub_pos.mpr h) (add_pos hk (mul_pos (mul_pos w u) v))

theorem bounds (hb : 0 < b) (hx : 0 ≤ x) (h : x < y) :
    peakEq b x < (b+x+y)*(1+x)*(1+y) ∧
    (b+x+y)*(1+x)*(1+y) < peakEq b y := by
  have hy := hx.trans h.le
  unfold peakEq
  rw [sq,sq,← mul_assoc,← mul_assoc (b+2*y)]
  constructor
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (mul_lt_mul_of_pos_right (by linarith) (by positivity)) (by linarith)
      (by positivity) (by positivity)
  · apply mul_lt_mul_of_pos_right _ (by positivity)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : b+x+y < b+2*y) (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem peakMono (hb : 0 < b) : StrictMonoOn (peakEq b) (Ici 0) := by
  intro x hx y _ h
  exact (bounds hb hx h).1.trans (bounds hb hx h).2

theorem rising (hb : 0 < b) (hc : 0 < c) (he : peakEq b c = A*(1-b)) :
    StrictMonoOn (flow A b) (Icc 0 c) := by
  intro x hx y hy h
  have u : 0 ≤ x := hx.1
  have v : 0 ≤ y := hy.1
  have w := (bounds hb u h).2.trans_le ((peakMono hb).monotoneOn v hc.le hy.2)
  rw [he] at w
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (show 0 ≤ (1+x)*(1+y) by positivity)
  rw [posDiff A b u v]
  exact mul_pos (sub_pos.mpr h) (sub_pos.mpr w)

theorem falling (hb : 0 < b) (hc : 0 < c) (he : peakEq b c = A*(1-b)) :
    StrictAntiOn (flow A b) (Ici c) := by
  intro x hx y _ h
  have u : 0 ≤ x := hc.le.trans hx
  have v := u.trans h.le
  have w := lt_of_le_of_lt ((peakMono hb).monotoneOn hc.le u hx) (bounds hb u h).1
  rw [he] at w
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (show 0 ≤ (1+x)*(1+y) by positivity)
  rw [← neg_sub, neg_mul, posDiff A b u v, ← mul_neg, neg_sub]
  exact mul_pos (sub_pos.mpr h) (sub_pos.mpr w)

theorem extremes (hA : 0 < A) (hb : 0 < b) (hc : 0 < c) (p : ℝ) :
    (∃ a, a ≤ 0 ∧ p ≤ flow A b a) ∧ (∃ a, c ≤ a ∧ flow A b a ≤ p) := by
  have hp := abs_nonneg p
  constructor
  · let a := -(1+|p|)
    have ha : a ≤ 0 := by unfold a; linarith
    refine ⟨a,ha,?_⟩
    have ht : 0 ≤ temp A a := by unfold temp; positivity
    have h1 : |p| ≤ temp A a - a := by unfold a at *; linarith
    have h2 : 1 ≤ b+|a| := by rw [abs_of_nonpos ha]; unfold a; linarith
    exact (le_abs_self p).trans ((show |p| ≤ |p| * 1 by simp).trans
      (mul_le_mul h1 h2 zero_le_one (hp.trans h1)))
  · let a := c+A+1+|p|
    have ha : c ≤ a := by unfold a; linarith
    refine ⟨a,ha,?_⟩
    have ht : temp A a ≤ A := div_le_self hA.le (by linarith [abs_nonneg a])
    have h1 : |p| ≤ a - temp A a := by unfold a at *; linarith
    have h2 : 1 ≤ b+|a| := by rw [abs_of_nonneg (hc.le.trans ha)]; unfold a; linarith
    have h := (neg_le_abs p).trans ((show |p| ≤ |p| * 1 by simp).trans
      (mul_le_mul h1 h2 zero_le_one (hp.trans h1)))
    unfold flow
    rw [← neg_sub, neg_mul]
    linarith

theorem classify {lo hi : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hl : 0 ≤ lo) (hh : lo < hi)
    (hlow : peakEq b lo < A*(1-b)) (hhigh : A*(1-b) < peakEq b hi) :
    ∃ q ∈ Ioo lo hi, peakEq b q = A*(1-b) ∧
      (∀ r ≥ 0, peakEq b r = A*(1-b) → r = q) ∧
      regimes (states A b) (A*b) (flow A b q) := by
  have cont : Continuous (peakEq b) := by unfold peakEq; fun_prop
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc hh.le cont.continuousOn
    (show A*(1-b) ∈ Icc (peakEq b lo) (peakEq b hi) from ⟨hlow.le,hhigh.le⟩)
  have l : lo < q := lt_of_le_of_ne hq.1 (fun e => hlow.ne ((congrArg _ e).trans he))
  have u : q < hi := lt_of_le_of_ne hq.2 (fun e => hhigh.ne (he.symm.trans (congrArg _ e)))
  have h := hl.trans_lt l
  refine ⟨q,⟨l,u⟩,he,fun r hr er => (peakMono hb).injOn hr h.le (er.trans he.symm),?_⟩
  have cont' : Continuous (flow A b) := by
    unfold flow temp
    fun_prop (disch := intro x; positivity)
  have hk : 0 < A*(1-b) := by rw [← he]; unfold peakEq; positivity
  have t := threePieces h cont' (negBranch hk hb) (rising hb h he) (falling hb h he)
    (fun p => (extremes hA hb h p).1) (fun p => (extremes hA hb h p).2)
  have zero : flow A b 0 = A*b := by simp [flow,temp]
  rw [zero] at t
  refine ⟨t.1,fun p => ?_⟩
  rw [countTransfer]
  exact t.2 p
end LeanCAP.Classification

namespace LeanCAP.Classification
open Set

noncomputable def height (A b l u : ℝ) := (A / (1+u) - u)*(b+l)

theorem certified {A b lo hi : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hl : 0 ≤ lo) (hh : lo < hi)
    (hlow : peakEq b lo < A*(1-b)) (hhigh : A*(1-b) < peakEq b hi)
    (ht : hi ≤ A/(1+hi)) :
    ∃ q ∈ Ioo lo hi, peakEq b q = A*(1-b) ∧
      (∀ r ≥ 0, peakEq b r = A*(1-b) → r = q) ∧
      flow A b q ∈ Icc (height A b lo hi) (height A b hi lo) ∧
      regimes (states A b) (A*b) (flow A b q) := by
  obtain ⟨q,hq,he,hu,hr⟩ := classify hA hb hl hh hlow hhigh
  refine ⟨q,hq,he,hu,?_,hr⟩
  have h := hl.trans hq.1.le
  have l := sub_le_sub (div_le_div_of_nonneg_left hA.le
    (by positivity : 0 < 1+q) (add_le_add (le_refl 1) hq.2.le)) hq.2.le
  have u := sub_le_sub (div_le_div_of_nonneg_left hA.le
    (by positivity : 0 < 1+lo) (add_le_add (le_refl 1) hq.1.le)) hq.1.le
  unfold flow height temp
  rw [abs_of_nonneg h]
  exact ⟨mul_le_mul l (add_le_add (le_refl b) hq.1.le) (by positivity) ((sub_nonneg.mpr ht).trans l),
    mul_le_mul u (add_le_add (le_refl b) hq.2.le) (by positivity) (((sub_nonneg.mpr ht).trans l).trans u)⟩

end LeanCAP.Classification

namespace LeanCAP.Classification
open Set
variable {a b m : ℝ} {P : ℝ → Prop}

def cell (P : ℝ → Prop) (a b : ℝ) := {x | a < x ∧ x < b ∧ P x}

theorem splitCell (P : ℝ → Prop) (ha : a < m) (hb : m < b) :
    (cell P a b).encard = (cell P a m).encard +
      {x | x = m ∧ P x}.encard + (cell P m b).encard := by
  have e : cell P a b = cell P a m ∪ {x | x = m ∧ P x} ∪ cell P m b := by
    ext x
    constructor
    · rintro ⟨l,h,p⟩
      rcases lt_trichotomy x m with u|u|u
      · exact Or.inl (Or.inl ⟨l,u,p⟩)
      · exact Or.inl (Or.inr ⟨u,p⟩)
      exact Or.inr ⟨u,h,p⟩
    · rintro ((⟨l,h,p⟩|⟨rfl,p⟩)|⟨l,h,p⟩)
      · exact ⟨l,h.trans hb,p⟩
      · exact ⟨ha,hb,p⟩
      exact ⟨ha.trans l,h,p⟩
  have h : Disjoint (cell P a m) {x | x = m ∧ P x} :=
    disjoint_left.mpr fun _ u v => u.2.1.ne v.1
  have k : Disjoint (cell P a m ∪ {x | x = m ∧ P x}) (cell P m b) := by
    apply disjoint_left.mpr
    rintro x (l|l) r
    · exact l.2.1.asymm r.1
    exact r.1.ne l.1.symm
  rw [e, encard_union_eq k, encard_union_eq h]

theorem atPoint (P : ℝ → Prop) (m : ℝ) [Decidable (P m)] :
    {x | x = m ∧ P x}.encard = if P m then 1 else 0 := by
  apply singleCount
  · constructor
    · rintro ⟨x,rfl,h⟩
      exact h
    exact fun h => ⟨_,rfl,h⟩
  exact fun _ h _ k => h.1.trans k.1.symm

theorem emptyCell (P : ℝ → Prop) (h : ∀ x, a < x → x < b → P x → False) :
    (cell P a b).encard = 0 :=
  encard_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun ⟨x,l,u,p⟩ => h x l u p))

theorem oneCell (P : ℝ → Prop) (f : ℝ → ℝ)
    (hab : a < b) (hf : Continuous f) (ha : f a < 0) (hb : 0 < f b)
    (he : ∀ x, a < x → x < b → (P x ↔ f x = 0))
    (inc : ∀ x y, a < x → x < y → y < b → 0 < f y - f x) :
    (cell P a b).encard = 1 := by
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hab.le hf.continuousOn
    (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨ha.le,hb.le⟩)
  have l := lt_of_le_of_ne hx.1 (fun e => ha.ne ((congrArg f e).trans h))
  have u := lt_of_le_of_ne hx.2 (fun e => hb.ne (h.symm.trans (congrArg f e)))
  apply encard_eq_one.mpr
  refine ⟨x,?_⟩
  ext y
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨i,j,k⟩
    have hy := (he y i j).mp k
    rcases lt_trichotomy y x with t|t|t
    · linarith [inc y x i t u]
    · exact t
    linarith [inc x y l t j]
  · rintro rfl
    exact ⟨l,u,(he _ l u).mpr h⟩

end LeanCAP.Classification
namespace LeanCAP.Classification
open Set
theorem closedCount (P : ℝ → Prop) {a b : ℝ} (h : a < b) :
    {x | a ≤ x ∧ x ≤ b ∧ P x}.encard =
    {x | x = a ∧ P x}.encard + (cell P a b).encard + {x | x = b ∧ P x}.encard := by
  have e : {x | a ≤ x ∧ x ≤ b ∧ P x} =
      {x | x = a ∧ P x} ∪ cell P a b ∪ {x | x = b ∧ P x} := by
    ext x
    constructor
    · rintro ⟨l,u,p⟩
      rcases l.eq_or_lt with rfl|s
      · exact Or.inl (Or.inl ⟨rfl,p⟩)
      rcases u.eq_or_lt with rfl|t
      · exact Or.inr ⟨rfl,p⟩
      exact Or.inl (Or.inr ⟨s,t,p⟩)
    · rintro ((⟨rfl,p⟩|⟨l,u,p⟩)|⟨rfl,p⟩)
      · exact ⟨le_rfl,h.le,p⟩
      · exact ⟨l.le,u.le,p⟩
      exact ⟨h.le,le_rfl,p⟩
  have d : Disjoint {x | x = a ∧ P x} (cell P a b) :=
    disjoint_left.mpr fun _ u v => v.1.ne u.1.symm
  have k : Disjoint ({x | x = a ∧ P x} ∪ cell P a b) {x | x = b ∧ P x} := by
    apply disjoint_left.mpr
    rintro x (l|l) r
    · exact h.ne (l.1.symm.trans r.1)
    exact l.2.1.ne r.1
  rw [e, encard_union_eq k, encard_union_eq d]

theorem reduceRational {n d p g v k s t : ℝ} {m : ℕ}
    (factor : n-p*d = g*v) (powers : (g*d)^m = (n-p*d)*k)
    (bez : g*s+d*t = 1) :
    (d ≠ 0 ∧ n/d = p) ↔ g = 0 := by
  constructor
  · rintro ⟨hd,he⟩
    rw [(div_eq_iff hd).mp he, sub_self, zero_mul] at powers
    exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero powers)).resolve_right hd
  · intro h
    rw [h,zero_mul,zero_add] at bez
    have hd : d ≠ 0 := fun e => by rw [e,zero_mul] at bez; exact zero_ne_one bez
    rw [h,zero_mul] at factor
    exact ⟨hd,(div_eq_iff hd).mpr (sub_eq_zero.mp factor)⟩
end LeanCAP.Classification
