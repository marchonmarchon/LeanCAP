import Growth
namespace Trusted.Neutral
open Matrix Lyap Growth
open scoped ComplexConjugate
variable {n : ℕ}

def prod (X Y : ZM n) (i j : Fin n) := isum (fun k => X i k * Y k j)
def nilTest (N : ZM n) : ZM n → List (ZM n) → Bool
  | X, [] => decide (∀ i j, X i j = 0)
  | X, Y::t => decide (∀ i j, prod X N i j = Y i j) && nilTest N Y t

structure Bound (n : ℕ) where
  s : ℤ
  B : ZM n
  N : ZM n
  S : ZM n
  powers : List (ZM n)
  P : ZM n
  b : ℤ
  L : ZM n
  d : Fin n → ℤ
  c : ℤ
  R : ZM n

def valid (A : Tri.Mat n) (w : Bound n) :=
  0 < w.s ∧ 0 < w.c ∧ 0 < w.b ∧ (∀ i, 0 ≤ w.d i) ∧
  nilTest w.N w.N w.powers = true ∧
  ∀ i j, (w.B i j : ℚ) = (w.s : ℚ) * A i j ∧
    w.S i j = w.B i j - w.N i j ∧ prod w.B w.N i j = prod w.N w.B i j ∧
    w.P i j = (if i = j then w.b else 0) + isum (fun k => w.L k i * (w.d k * w.L k j)) ∧
    isum (fun k => w.S k i * w.P k j) + isum (fun k => w.P i k * w.S k j) =
      -w.c * isum (fun k => w.R k i * w.R k j)
instance (A : Tri.Mat n) (w : Bound n) : Decidable (valid A w) := by
  unfold valid
  infer_instance

noncomputable section
theorem transfer (B : CM n) (N X : ZM n) (t : List (ZM n))
    (h : nilTest N X t = true) (hk : ∀ y : V n, liftZ N *ᵥ y = 0 → liftZ X *ᵥ y = 0) (hc : B * liftZ N = liftZ N * B)
    (z : ℂ) (x : V n) (hx : x ≠ 0) (he : B *ᵥ x = z • x) :
    ∃ y : V n, y ≠ 0 ∧ B *ᵥ y = z • y ∧ liftZ X *ᵥ y = 0 := by
  induction t generalizing X with
  | nil =>
    simp [nilTest] at h
    have hz : liftZ X = 0 := by apply Matrix.ext; intro i j; simp [liftZ,h]
    exact ⟨x,hx,he,by rw [hz,zero_mulVec]⟩
  | cons Y t ih =>
    simp only [nilTest,Bool.and_eq_true,decide_eq_true_eq] at h
    have eq : liftZ X * liftZ N = liftZ Y := by
      apply Matrix.ext
      intro i j
      have hh := congrArg (fun z : ℤ => (z : ℂ)) (h.1 i j)
      simpa [prod,isum,List.sum_ofFn,liftZ,Matrix.mul_apply] using hh
    obtain ⟨y,hy,ey,ky⟩ := ih Y h.2 (by intro a ha; rw [← eq,← mulVec_mulVec,ha,mulVec_zero])
    by_cases ny : liftZ N *ᵥ y = 0
    · exact ⟨y,hy,ey,hk y ny⟩
    refine ⟨liftZ N *ᵥ y,ny,?_,?_⟩
    · rw [mulVec_mulVec,hc,← mulVec_mulVec,ey,mulVec_smul]
    · rw [mulVec_mulVec,eq,ky]

theorem nonpos (S P R : CM n) (c : ℝ) (hc : 0 < c) (hp : Positive P)
    (he : Sᴴ * P + P * S = (-(c : ℂ)) • (Rᴴ * R))
    (z : ℂ) (x : V n) (hx : x ≠ 0) (hz : S *ᵥ x = z • x) : z.re ≤ 0 := by
  have h := congrArg (fun M : CM n => star x ⬝ᵥ (M *ᵥ x)) he
  dsimp only at h
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_add,form_prod,hz,
    mulVec_smul,star_smul,smul_dotProduct,dotProduct_smul,smul_mulVec,← mulVec_mulVec,
    dotProduct_smul,form_prod,smul_eq_mul,smul_eq_mul,smul_eq_mul,← add_mul,Complex.star_def,
    add_comm,Complex.add_conj] at h
  have h' := congrArg Complex.re h
  rw [Complex.re_ofReal_mul,neg_mul,Complex.neg_re,Complex.re_ofReal_mul] at h'
  have nn : 0 ≤ (star (R *ᵥ x) ⬝ᵥ (R *ᵥ x)).re := by
    by_cases e : R *ᵥ x = 0
    · simp [e]
    exact (mass _ e).le
  by_contra! hn
  have a := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hn) (hp x hx)
  linarith [mul_nonneg hc.le nn]
theorem quiet (A : Tri.Mat n) (w : Bound n) (h : valid A w)
    : Quiet (Tri.characteristic A) := by
  obtain ⟨hs,hc,hb,hd,ht,e⟩ := h
  have hp : Positive (liftZ w.P) := by
    apply positive _ (liftZ w.L) (w.b : ℝ) (fun i => (w.d i : ℝ)) (by exact_mod_cast hb)
    · intro i
      exact_mod_cast hd i
    apply Matrix.ext
    intro i j
    have he := congrArg (fun z : ℤ => (z : ℂ)) (e i j).2.2.2.1
    by_cases hij : i = j <;>
      simpa [liftZ,Matrix.mul_apply,Matrix.one_apply,Matrix.diagonal_apply,ite_mul,
        smul_eq_mul,isum,List.sum_ofFn,hij] using he
  have he : (liftZ w.S)ᴴ * liftZ w.P + liftZ w.P * liftZ w.S =
      (-(w.c : ℂ)) • ((liftZ w.R)ᴴ * liftZ w.R) := by
    apply Matrix.ext
    intro i j
    have hh := congrArg (fun z : ℤ => (z : ℂ)) (e i j).2.2.2.2
    by_cases hij : i = j <;>
      simpa [liftZ,Matrix.mul_apply,Matrix.one_apply,smul_eq_mul,isum,List.sum_ofFn,hij] using hh
  intro z hz
  obtain ⟨x,hx,hm⟩ := Matrix.exists_mulVec_eq_zero_iff (M := Tri.pencil A z) |>.mpr hz
  have eq : (w.s : ℂ) • Tri.pencil A z =
      ((w.s : ℂ) * z) • (1 : CM n) - liftZ w.B := by
    apply Matrix.ext
    intro i j
    have hij := congrArg (fun q : ℚ => (q : ℂ)) (e i j).1
    by_cases hij' : i = j <;>
      simp [Tri.pencil,liftZ,smul_eq_mul,hij',mul_sub] at hij ⊢ <;> exact hij.symm
  have hh := congrArg (fun M : CM n => M *ᵥ x) eq
  dsimp only at hh
  rw [smul_mulVec,hm,smul_zero,sub_mulVec,smul_mulVec,one_mulVec] at hh
  have comm : liftZ w.B * liftZ w.N = liftZ w.N * liftZ w.B := by
    apply Matrix.ext
    intro i j
    have e' := congrArg (fun z : ℤ => (z : ℂ)) (e i j).2.2.1
    simpa [liftZ,prod,isum,List.sum_ofFn,Matrix.mul_apply] using e'
  obtain ⟨y,hy,ey,ny⟩ := transfer _ _ _ _ ht (fun _ h => h) comm _ _ hx (sub_eq_zero.mp hh.symm).symm
  have diff : liftZ w.S = liftZ w.B - liftZ w.N := by
    apply Matrix.ext
    intro i j
    simp [liftZ,(e i j).2.1]
  have hn := nonpos _ _ (liftZ w.R) (w.c : ℝ) (by exact_mod_cast hc) hp (by simpa using he)
    ((w.s : ℂ) * z) y hy (by rw [diff,sub_mulVec,ey,ny,sub_zero])
  simp at hn
  exact nonpos_of_mul_nonpos_right hn (by exact_mod_cast hs)
end

def axisOK (A : Tri.Mat n) (h : Hint n) :=
  h.s ≠ 0 ∧
  (∀ i j, (h.B i j : ℚ) = (h.s : ℚ) * A i j) ∧
  max (massG (rest h.a (h.t.map Prod.fst))) (cost (rest h.a (h.t.map Prod.fst))) <
    max |h.b.1| |h.b.2| ∧
  h.v h.k ≠ (0,0) ∧ step h.B h.p h.u (fun _ => (0,0)) h.a h.v ∧
  chain h.B h.p h.u h.k h.v ((h.b,h.w)::h.t) = true
instance (A : Tri.Mat n) (h : Hint n) : Decidable (axisOK A h) := by unfold axisOK; infer_instance

noncomputable section
theorem atRoot (A : Tri.Mat n) (h : Hint n) (e : axisOK A h)
    (z : ℂ) (he : hor (h.a::h.b::h.t.map Prod.fst) z = 0) :
    Tri.characteristic A ((liftG h.p + z) / (h.s : ℂ)) = 0 := by
  obtain ⟨hs,hm,hr,hne,h0,hc⟩ := e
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
  have sn : (h.s : ℂ) ≠ 0 := by exact_mod_cast hs
  let r := (liftG h.p + z) / (h.s : ℂ)
  change Tri.characteristic A r = 0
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

theorem neutral (A : Tri.Mat n) (w : Bound n) (a b : Hint n)
    (hw : valid A w) (ha : axisOK A a) (hb : axisOK A b)
    (hs : b.s = -a.s) (hp : b.p = a.p)
    (hc : b.a::b.b::b.t.map Prod.fst = a.a::a.b::a.t.map Prod.fst) :
    Means (Tri.characteristic A) .neutral := by
  have hq := quiet A w hw
  obtain ⟨z,_,hz⟩ := Growth.root _ _ _ ha.2.2.1
  have h1 := atRoot A a ha z hz
  have h2 := atRoot A b hb z (by rw [hc]; exact hz)
  rw [hs,hp,Int.cast_neg,div_neg] at h2
  have hh := hq _ h2
  rw [Complex.neg_re] at hh
  exact ⟨hq,_,h1,le_antisymm (hq _ h1) (neg_nonpos.mp hh)⟩

def Certified (raw : String) (l : Label) : Prop :=
  ∃ rs : Tri.Rows, Tri.readRows raw = some rs ∧ Tri.square rs ∧
    (4 ≤ rs.length ∧ rs.length ≤ 10) ∧
    (∀ i j : Fin rs.length, rs[i.val][j.val]? = some (Tri.entries rs i j)) ∧
    l = .neutral ∧ Means (Tri.characteristic (Tri.entries rs)) l

theorem sound (t : Batch.Table) (rs : Tri.Rows) (w : Bound rs.length) (a b : Hint rs.length)
    (hn : t ≠ []) (hs : ∀ r ∈ t, Batch.safe r)
    (hr : t.mapM (fun r => r.mapM Batch.number) = some rs)
    (hq : Tri.square rs) (hd : 4 ≤ rs.length ∧ rs.length ≤ 10)
    (hw : valid (Tri.entries rs) w) (ha : axisOK (Tri.entries rs) a) (hb : axisOK (Tri.entries rs) b)
    (hs' : b.s = -a.s) (hp : b.p = a.p)
    (hc : b.a::b.b::b.t.map Prod.fst = a.a::a.b::a.t.map Prod.fst) : Certified (Batch.render t) .neutral :=
  ⟨rs,(Batch.parsed t hn hs).trans hr,hq,hd,Tri.entry_exact rs hq,rfl,neutral _ w a b hw ha hb hs' hp hc⟩
end
end Trusted.Neutral
#print axioms Trusted.Neutral.sound
