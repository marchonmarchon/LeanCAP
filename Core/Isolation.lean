import Enclosure
namespace Trusted.Enclosure
open RatField
abbrev Scalar := RatField.Expr 1
abbrev line (x : ℝ) : Space 1 := fun _ => x
noncomputable def f (e : Scalar) (x : ℝ) := eval (line x) e
def atQ (e : Scalar) (x : ℚ) := RatField.val (fun _ => x) e
def extent (b : Box) := bound (fun _ : Fin 1 => b)
def slope (b : Box) : Scalar → Box
  | .x _ => con 1
  | .c _ => con 0
  | .add u v => plus (slope b u) (slope b v)
  | .mul u v => plus (times (extent b u) (slope b v)) (times (extent b v) (slope b u))
  | .inv u => times (times (con (-1)) (times (recip (extent b u)) (recip (extent b u)))) (slope b u)
def ok (b : Box) := valid (fun _ : Fin 1 => b)
variable {b : Box} {x y : ℝ}
theorem secant (e : Scalar) (h : ok b e = true) (hx : inside b x) (hy : inside b y) :
    ∃ k : ℝ, inside (slope b e) k ∧ f e y - f e x = k*(y-x) := by
  unfold f; unfold ok at h
  induction e with
  | x i => exact ⟨1,by simpa using constant 1,by simp [eval,line]⟩
  | c r => exact ⟨0,by simpa using constant 0,by simp [eval]⟩
  | add u v hu hv =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨i,hi,di⟩ := hu h.1
    obtain ⟨j,hj,dj⟩ := hv h.2
    refine ⟨i+j,sum hi hj,?_⟩
    simp only [eval,add_mul,← di,← dj]
    ring
  | mul u v hu hv =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨i,hi,di⟩ := hu h.1
    obtain ⟨j,hj,dj⟩ := hv h.2
    have uy := (rangeOK _ _ h.1 (line y) (fun _ => hy)).2.1
    have vx := (rangeOK _ _ h.2 (line x) (fun _ => hx)).2.1
    refine ⟨_,sum (product uy hj) (product vx hi),?_⟩
    simp only [eval,add_mul,mul_assoc,← di,← dj]
    ring
  | inv u hu =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨i,hi,di⟩ := hu h.1
    have uy := (rangeOK _ _ h.1 (line y) (fun _ => hy)).2.1
    have ux := (rangeOK _ _ h.1 (line x) (fun _ => hx)).2.1
    have ny := nonzero uy h.2
    have nx := nonzero ux h.2
    refine ⟨_,product (product (constant (-1)) (product (inverse uy h.2) (inverse ux h.2))) hi,?_⟩
    simp only [eval,mul_assoc,← di,Rat.cast_neg,Rat.cast_one]
    field_simp
    ring

def sub (a b : Box) := b.lo ≤ a.lo ∧ a.hi ≤ b.hi
instance (a b : Box) : Decidable (sub a b) := by unfold sub; infer_instance
theorem liftIn {a b : Box} (s : sub a b) (h : inside a x) : inside b x :=
  ⟨le_trans (by exact_mod_cast s.1 : (b.lo : ℝ) ≤ a.lo) h.1,
    le_trans h.2 (by exact_mod_cast s.2)⟩

def crosses (e : Scalar) (c : Box) :=
  (atQ e c.lo ≤ 0 ∧ 0 ≤ atQ e c.hi) ∨ (atQ e c.hi ≤ 0 ∧ 0 ≤ atQ e c.lo)
instance (e : Scalar) (c : Box) : Decidable (crosses e c) := by unfold crosses; infer_instance
theorem root (e : Scalar) (c : Box) (h : ok b e = true) (s : sub c b)
    (hl : c.lo ≤ c.hi) (hc : crosses e c) : ∃ t, inside c t ∧ f e t = 0 := by
  have ct : ContinuousOn (f e) (Set.Icc (c.lo : ℝ) c.hi) := by
    intro x hx
    have r := (rangeOK _ _ h (line x) (fun _ => liftIn s hx)).2.2
    exact (r.comp (x := x) (continuous_pi (fun _ => continuous_id) : Continuous line).continuousAt).continuousWithinAt
  have hl' : (c.lo : ℝ) ≤ c.hi := by exact_mod_cast hl
  have eq (q : ℚ) : f e q = (atQ e q : ℝ) := exact_val (fun _ => q) e
  rcases hc with hc|hc
  · apply intermediate_value_Icc hl' ct
    rw [eq,eq,Set.mem_Icc]
    exact_mod_cast hc
  · apply intermediate_value_Icc' hl' ct
    rw [eq,eq,Set.mem_Icc]
    exact_mod_cast hc

inductive Tree where
  | square (u : Scalar) (child : Tree)
  | skip
  | one (c : Box)
  | cut (m : ℚ) (left right : Tree)
def results : Tree → List Box
  | .square _ t => results t
  | .skip => []
  | .one c => [c]
  | .cut _ l r => results l ++ results r
def test (e : Scalar) (b : Box) : Tree → Bool
  | .square u t => decide (e = .mul u u) && test u b t
  | .skip => ok b e && avoids (extent b e)
  | .one c => ok b e && avoids (slope b e) && decide (sub c b ∧ c.lo ≤ c.hi ∧ crosses e c)
  | .cut m l r => decide (b.lo < m ∧ m < b.hi) && test e ⟨b.lo,m⟩ l && test e ⟨m,b.hi⟩ r
def Covers (e : Scalar) (b : Box) (cs : List Box) : Prop :=
  (∀ t, inside b t → Domain (line t) e ∧ (f e t = 0 → ∃ c ∈ cs, inside c t)) ∧
  ∀ c ∈ cs, sub c b ∧ ∃! t, inside c t ∧ f e t = 0

theorem coverage (e : Scalar) (t : Tree) (h : test e b t = true) : Covers e b (results t) := by
  induction t generalizing b e with
  | square u t ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,v⟩ := h
    have r := ih u v
    have z (x : ℝ) : f (.mul u u) x = 0 ↔ f u x = 0 := by simp [f,eval]
    constructor
    · intro x hx
      obtain ⟨d,k⟩ := r.1 x hx
      exact ⟨⟨d,d⟩,fun w => k ((z x).mp w)⟩
    · intro a ha
      simp only [z]
      exact r.2 a ha
  | skip =>
    simp only [test,Bool.and_eq_true] at h
    refine ⟨fun x hx => ?_,by simp [results]⟩
    have d := rangeOK _ _ h.1 (line x) (fun _ => hx)
    exact ⟨d.1,fun z => False.elim (nonzero d.2.1 h.2 z)⟩
  | one c =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨v,s⟩,sbc,le,cr⟩ := h
    obtain ⟨x,hx,z⟩ := root e c v sbc le cr
    have unique (y : ℝ) (hy : inside b y) (w : f e y = 0) : y = x := by
      obtain ⟨k,hk,d⟩ := secant e v (liftIn sbc hx) hy
      rw [z,w,sub_zero] at d
      exact sub_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left (nonzero hk s))
    constructor
    · intro y hy
      refine ⟨(rangeOK _ _ v (line y) (fun _ => hy)).1,fun w => ⟨c,by simp [results],?_⟩⟩
      rwa [unique y hy w]
    · intro a ha
      simp [results] at ha
      subst a
      exact ⟨sbc,x,⟨hx,z⟩,fun y p => unique y (liftIn sbc p.1) p.2⟩
  | cut m l r il ir =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨lo,hi⟩,vl⟩,vr⟩ := h
    have L := il e vl
    have R := ir e vr
    simp only [Covers,results,List.mem_append]
    constructor
    · intro x hx
      rcases le_total x (m : ℝ) with p|p
      · obtain ⟨d,q⟩ := L.1 x ⟨hx.1,p⟩
        refine ⟨d,fun z => ?_⟩
        obtain ⟨c,hc,u⟩ := q z
        exact ⟨c,.inl hc,u⟩
      · obtain ⟨d,q⟩ := R.1 x ⟨p,hx.2⟩
        refine ⟨d,fun z => ?_⟩
        obtain ⟨c,hc,u⟩ := q z
        exact ⟨c,.inr hc,u⟩
    · intro c hc
      rcases hc with p|p
      · obtain ⟨⟨a,d⟩,q⟩ := L.2 c p
        exact ⟨⟨a,d.trans hi.le⟩,q⟩
      · obtain ⟨⟨a,d⟩,q⟩ := R.2 c p
        exact ⟨⟨lo.le.trans a,d⟩,q⟩

def Isolated (raw : String) (cs : List Box) : Prop :=
  ∃ b e, readRaw 1 raw = some ([b],e) ∧ b.lo ≤ b.hi ∧
    cs.Pairwise (fun u v => u.hi < v.lo) ∧ Covers e b cs
theorem isolate (raw : String) (b : Box) (e : Scalar) (cs : List Box) (t : Tree)
    (hp : readRaw 1 raw = some ([b],e)) (hl : b.lo ≤ b.hi)
    (ht : test e b t = true) (hr : results t = cs) (hd : cs.Pairwise (fun u v => u.hi < v.lo)) :
    Isolated raw cs := by
  subst cs
  exact ⟨b,e,hp,hl,hd,coverage e t ht⟩
end Trusted.Enclosure
#print axioms Trusted.Enclosure.isolate
