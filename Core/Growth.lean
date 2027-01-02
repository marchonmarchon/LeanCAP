import Lyapunov
namespace Trusted.Growth
open Matrix Lyap
abbrev G := ℤ × ℤ
def size (a : G) : ℤ := |a.1| + |a.2|
def massG : List G → ℤ
  | [] => 0
  | a::t => size a + massG t
def cost : List G → ℤ
  | [] => 0
  | _::t => massG t + cost t

noncomputable section
def liftG (a : G) : ℂ := ⟨a.1,a.2⟩
def hor : List G → ℂ → ℂ
  | [],_ => 0
  | a::t,z => liftG a + z * hor t z

theorem bounds (t : List G) (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖hor t x‖ ≤ (massG t : ℝ) ∧
    ‖hor t x - hor t y‖ ≤ (cost t : ℝ) * ‖x-y‖ := by
  induction t with
  | nil => simp [hor,massG,cost]
  | cons a t ih =>
    have ha : ‖liftG a‖ ≤ (size a : ℝ) := by
      simpa [liftG,size] using Complex.norm_le_abs_re_add_abs_im (liftG a)
    simp only [hor,massG,cost,Int.cast_add,add_sub_add_left_eq_sub]
    constructor
    · refine (norm_add_le _ _).trans (add_le_add ha ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans ih.1
    · rw [show x * hor t x - y * hor t y =
          (x-y)*hor t x + y*(hor t x - hor t y) by ring,add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right ih.1 (norm_nonneg _)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans ih.2

def rest (a : G) (t : List G) := a::(0,0)::t
theorem root (a b : G) (t : List G)
    (h : max (massG (rest a t)) (cost (rest a t)) < max |b.1| |b.2|) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ hor (a::b::t) z = 0 := by
  let u := rest a t
  have hb : max |(b.1:ℝ)| |(b.2:ℝ)| ≤ ‖liftG b‖ :=
    max_le (Complex.abs_re_le_norm (liftG b)) (Complex.abs_im_le_norm (liftG b))
  have h' : max (massG u : ℝ) (cost u : ℝ) < max |(b.1:ℝ)| |(b.2:ℝ)| := by
    exact_mod_cast h
  obtain ⟨hm,hc⟩ := max_lt_iff.mp (lt_of_lt_of_le h' hb)
  have hp : 0 < ‖liftG b‖ :=
    lt_of_le_of_lt ((norm_nonneg _).trans (bounds u 0 0 (by simp) (by simp)).1) hm
  let f := fun z => -(hor u z) / liftG b
  have cont (l : List G) : Continuous (hor l) := by
    induction l with
    | nil => exact continuous_const
    | cons a l ih => exact continuous_const.add (continuous_id.mul ih)
  have cf : Continuous f := (cont u).neg.div_const _
  obtain ⟨z,hz,hmin⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMinOn
    ⟨0, by simp⟩ (continuous_id.sub cf).norm.continuousOn
  have small : ‖z‖ ≤ 1 := by simpa using hz
  have maps : ‖f z‖ ≤ 1 := by
    dsimp [f]
    rw [norm_div,norm_neg,div_le_iff₀ hp,one_mul]
    exact (bounds u z z small small).1.trans hm.le
  have fix : z = f z := by
    by_contra hne
    have lower : ‖z - f z‖ ≤ ‖f z - f (f z)‖ := hmin (show f z ∈ Metric.closedBall (0:ℂ) 1 by simpa)
    have upper : ‖f z - f (f z)‖ < ‖z - f z‖ := by
      change ‖-hor u z / liftG b - -hor u (f z) / liftG b‖ < _
      rw [← sub_div,show -hor u z - -hor u (f z) = -(hor u z - hor u (f z)) by ring,norm_div,norm_neg,div_lt_iff₀ hp,mul_comm _ ‖liftG b‖]
      exact lt_of_le_of_lt (bounds u z (f z) small maps).2
        (mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    exact (not_lt.mpr lower) upper
  have eq := (eq_div_iff (norm_pos_iff.mp hp)).mp fix
  have zero : liftG (0,0) = 0 := by apply Complex.ext <;> simp [liftG]
  refine ⟨z,small,?_⟩
  simp only [u,rest,hor,zero,zero_add] at eq ⊢
  rw [mul_add,eq]
  ring
end

variable {n : ℕ}
abbrev GV (n : ℕ) := Fin n → G
abbrev Term (n : ℕ) := G × GV n
def gv (xs : List G) : GV n := fun i => xs[i.val]?.getD (0,0)
def step (B : ZM n) (p : G) (u prev : GV n) (a : G) (v : GV n) :=
  ∀ i, isum (fun j => B i j * (v j).1) =
    (prev i).1 + a.1*(u i).1 - a.2*(u i).2 + p.1*(v i).1 - p.2*(v i).2 ∧
    isum (fun j => B i j * (v j).2) =
    (prev i).2 + a.1*(u i).2 + a.2*(u i).1 + p.1*(v i).2 + p.2*(v i).1
instance (B : ZM n) (p : G) (u prev : GV n) (a : G) (v : GV n) :
    Decidable (step B p u prev a v) := by unfold step; infer_instance

def chain (B : ZM n) (p : G) (u : GV n) (k : Fin n) : GV n → List (Term n) → Bool
  | prev,[] => decide (∀ i, prev i = (0,0))
  | prev,(a,v)::t => decide (step B p u prev a v ∧ v k = (0,0)) && chain B p u k v t

noncomputable section
def cv (v : GV n) : V n := fun i => liftG (v i)
def vec : List (Term n) → ℂ → V n
  | [],_ => 0
  | (_,v)::t,z => cv v + z • vec t z

theorem row (B : ZM n) (p : G) (u prev : GV n) (a : G) (v : GV n)
    (h : step B p u prev a v) :
    liftZ B *ᵥ cv v = cv prev + liftG a • cv u + liftG p • cv v := by
  funext i
  obtain ⟨hr,hi⟩ := h i
  apply Complex.ext
  · have he := congrArg (fun t : ℤ => (t : ℝ)) hr
    simp [isum,List.sum_ofFn] at he
    simp [mulVec,dotProduct,liftZ,cv,liftG,Complex.re_sum,he]
    ring
  · have he := congrArg (fun t : ℤ => (t : ℝ)) hi
    simp [isum,List.sum_ofFn] at he
    simp [mulVec,dotProduct,liftZ,cv,liftG,Complex.im_sum,he]
    ring

theorem expand (B : ZM n) (p : G) (u prev : GV n) (a : G) (v : GV n)
    (t : List (Term n)) (z : ℂ) (h : step B p u prev a v)
    (ih : liftZ B *ᵥ vec t z = cv v + hor (t.map Prod.fst) z • cv u +
        (liftG p + z) • vec t z) :
    liftZ B *ᵥ vec ((a,v)::t) z = cv prev + hor (a::t.map Prod.fst) z • cv u +
        (liftG p + z) • vec ((a,v)::t) z := by
  rw [vec, mulVec_add, mulVec_smul, row B p u prev a v h, ih, hor]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem tail_eq (B : ZM n) (p : G) (u : GV n) (k : Fin n) (prev : GV n)
    (t : List (Term n)) (z : ℂ) (h : chain B p u k prev t = true) :
    vec t z k = 0 ∧ liftZ B *ᵥ vec t z = cv prev + hor (t.map Prod.fst) z • cv u +
        (liftG p + z) • vec t z := by
  induction t generalizing prev with
  | nil =>
    simp [chain] at h
    have hp : cv prev = 0 := by funext i; apply Complex.ext <;> simp [cv,h,liftG]
    simp [vec,hor,hp]
  | cons head t ih =>
    obtain ⟨a,v⟩ := head
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hz,ht⟩ := ih v h.2
    refine ⟨?_,expand B p u prev a v t z h.1.1 ht⟩
    apply Complex.ext <;> simp [vec,hz,cv,h.1.2,liftG]
end

structure Hint (n : ℕ) where
  s : ℤ
  B : ZM n
  p : G
  u : GV n
  k : Fin n
  a : G
  v : GV n
  b : G
  w : GV n
  t : List (Term n)

def ok (A : Tri.Mat n) (h : Hint n) :=
  0 < h.s ∧ 1 < h.p.1 ∧
  (∀ i j, (h.B i j : ℚ) = (h.s : ℚ) * A i j) ∧
  max (massG (rest h.a (h.t.map Prod.fst))) (cost (rest h.a (h.t.map Prod.fst))) <
    max |h.b.1| |h.b.2| ∧
  h.v h.k ≠ (0,0) ∧ step h.B h.p h.u (fun _ => (0,0)) h.a h.v ∧
  chain h.B h.p h.u h.k h.v ((h.b,h.w)::h.t) = true
instance (A : Tri.Mat n) (h : Hint n) : Decidable (ok A h) := by unfold ok; infer_instance

noncomputable section
theorem growing (A : Tri.Mat n) (h : Hint n) (e : ok A h) :
    Means (Tri.characteristic A) .growing := by
  obtain ⟨hs,hp,hm,hr,hne,h0,hc⟩ := e
  obtain ⟨z,hz,he⟩ := root _ _ _ hr
  obtain ⟨ht,hu⟩ := tail_eq _ _ _ _ _ _ z hc
  let x := vec ((h.a,h.v)::(h.b,h.w)::h.t) z
  have hx : x ≠ 0 := by
    intro eq
    have hk : liftG (h.v h.k) = 0 := by
      have eq' := congrFun eq h.k
      change cv h.v h.k + z * vec ((h.b,h.w)::h.t) z h.k = 0 at eq'
      simpa [ht,cv] using eq'
    apply hne
    apply Prod.ext
    · simpa [liftG] using congrArg Complex.re hk
    · simpa [liftG] using congrArg Complex.im hk
  have zero : cv (n:=n) (fun _ => (0,0)) = 0 := by
    funext i
    apply Complex.ext <;> simp [cv,liftG]
  have eig : liftZ h.B *ᵥ x = (liftG h.p + z) • x := by
    have hh := expand _ _ _ _ _ _ _ _ h0 hu
    simp only [List.map_cons,he,zero,zero_smul,zero_add] at hh
    exact hh
  have sp : (0 : ℝ) < h.s := by exact_mod_cast hs
  have sn : (h.s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
  let r := (liftG h.p + z) / (h.s : ℂ)
  refine ⟨r,?_,?_⟩
  · have eq : (h.s : ℂ) • Tri.pencil A r =
        (liftG h.p + z) • (1 : CM n) - liftZ h.B := by
      have sr : (h.s : ℂ) * r = liftG h.p + z := mul_div_cancel₀ _ sn
      apply Matrix.ext
      intro i j
      have hij := congrArg (fun q : ℚ => (q : ℂ)) (hm i j)
      by_cases eq : i = j <;>
        simp [Tri.pencil,liftZ,smul_eq_mul,eq,mul_sub,sr] at hij ⊢ <;> exact hij.symm
    have hh := congrArg (fun M : CM n => M *ᵥ x) eq
    dsimp only at hh
    rw [smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec,eig,sub_self] at hh
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hx,(smul_eq_zero.mp hh).resolve_left sn⟩
  · have hp' : (1:ℝ) < h.p.1 := by exact_mod_cast hp
    have low := (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz)
    have pos : 0 < (liftG h.p + z).re := by simp only [Complex.add_re,liftG]; linarith
    change 0 < ((liftG h.p + z) / (h.s : ℂ)).re
    rw [← Complex.ofReal_intCast,Complex.div_ofReal_re]
    exact div_pos pos sp

def Certified (raw : String) (l : Label) : Prop :=
  ∃ rs : Tri.Rows, Tri.readRows raw = some rs ∧ Tri.square rs ∧
    (4 ≤ rs.length ∧ rs.length ≤ 10) ∧
    (∀ i j : Fin rs.length, rs[i.val][j.val]? = some (Tri.entries rs i j)) ∧
    l = .growing ∧ Means (Tri.characteristic (Tri.entries rs)) l

theorem sound (t : Batch.Table) (rs : Tri.Rows) (w : Hint rs.length)
    (hn : t ≠ []) (hs : ∀ r ∈ t, Batch.safe r)
    (hr : t.mapM (fun r => r.mapM Batch.number) = some rs)
    (hq : Tri.square rs) (hd : 4 ≤ rs.length ∧ rs.length ≤ 10)
    (hw : ok (Tri.entries rs) w) : Certified (Batch.render t) .growing :=
  ⟨rs,(Batch.parsed t hn hs).trans hr,hq,hd,Tri.entry_exact rs hq,rfl,growing _ w hw⟩
end
end Trusted.Growth
#print axioms Trusted.Growth.sound
