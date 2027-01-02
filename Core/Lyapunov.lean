import Batch
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
namespace Trusted.Lyap
open Matrix Complex
open scoped Matrix ComplexConjugate
noncomputable section
variable {n : ℕ}
abbrev CM (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev V (n : ℕ) := Fin n → ℂ

def Positive (P : CM n) := ∀ x : V n, x ≠ 0 → 0 < (star x ⬝ᵥ (P *ᵥ x)).re

theorem mass (x : V n) (hx : x ≠ 0) : 0 < (star x ⬝ᵥ x).re := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! he
    exact hx (funext he)
  obtain ⟨i,hi⟩ := h
  simp only [dotProduct,Pi.star_apply,Complex.star_def,mul_comm (conj _),Complex.mul_conj,
    Complex.re_sum,Complex.ofReal_re]
  exact Finset.sum_pos' (fun j _ => normSq_nonneg _) ⟨i,Finset.mem_univ i,normSq_pos.mpr hi⟩

theorem form_prod (B : CM n) (x y : V n) :
    star x ⬝ᵥ (Bᴴ *ᵥ y) = star (B *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec,star_mulVec]

theorem diag_nonneg (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (x : V n) :
    0 ≤ (star x ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ x)).re := by
  have step (i : Fin n) :
      (Matrix.diagonal (fun j => (d j : ℂ)) *ᵥ x) i = (d i : ℂ) * x i := by
    simp [mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]
  rw [dotProduct,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [step,Pi.star_apply,Complex.star_def,mul_left_comm, mul_comm (conj _), Complex.mul_conj]
  simpa using mul_nonneg (hd i) (normSq_nonneg (x i))

theorem positive (P L : CM n) (b : ℝ) (d : Fin n → ℝ) (hb : 0 < b)
    (hd : ∀ i, 0 ≤ d i)
    (hp : P = (b : ℂ) • (1 : CM n) + Lᴴ * (Matrix.diagonal (fun i => (d i : ℂ)) * L)) :
    Positive P := by
  intro x hx
  rw [hp,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      dotProduct_add,form_prod,dotProduct_smul,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos hb (mass x hx)) (diag_nonneg d hd _)

theorem eigen_negative (B P : CM n) (c : ℝ) (hc : 0 < c) (hp : Positive P)
    (he : Bᴴ * P + P * B = (-(c : ℂ)) • (1 : CM n))
    (z : ℂ) (x : V n) (hx : x ≠ 0) (hz : B *ᵥ x = z • x) : z.re < 0 := by
  have h := congrArg (fun M : CM n => star x ⬝ᵥ (M *ᵥ x)) he
  dsimp only at h
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_add,form_prod,hz,
    mulVec_smul,star_smul,smul_dotProduct,dotProduct_smul,smul_mulVec,one_mulVec,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,← add_mul,Complex.star_def,
    add_comm,Complex.add_conj] at h
  have h' := congrArg Complex.re h
  rw [Complex.re_ofReal_mul,neg_mul,Complex.neg_re,Complex.re_ofReal_mul] at h'
  by_contra! hn
  have a := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn) (hp x hx).le
  linarith [mul_pos hc (mass x hx)]
end
abbrev ZM (n : ℕ) := Fin n → Fin n → ℤ
structure Witness (n : ℕ) where
  scale : ℤ
  c : ℤ
  b : ℤ
  B : ZM n
  P : ZM n
  L : ZM n
  d : Fin n → ℤ

def vector (xs : List ℤ) : Fin n → ℤ := fun i => xs[i.val]?.getD 0
def mat (xs : List (List ℤ)) : ZM n := fun i => vector (xs[i.val]?.getD [])
def isum (f : Fin n → ℤ) := (List.ofFn f).sum
def valid (A : Tri.Mat n) (w : Witness n) :=
  0 < w.scale ∧ 0 < w.c ∧ 0 < w.b ∧ (∀ i, 0 ≤ w.d i) ∧
  ∀ i j, (w.B i j : ℚ) = (w.scale : ℚ) * A i j ∧
    w.P i j = (if i = j then w.b else 0) + isum (fun k => w.L k i * (w.d k * w.L k j)) ∧
    isum (fun k => w.B k i * w.P k j) + isum (fun k => w.P i k * w.B k j) =
      if i = j then -w.c else 0
instance (A : Tri.Mat n) (w : Witness n) : Decidable (valid A w) := by
  unfold valid
  infer_instance

noncomputable section
def liftZ (M : ZM n) : CM n := Matrix.of fun i j => (M i j : ℂ)

theorem stable (A : Tri.Mat n) (w : Witness n) (h : valid A w)
    : Means (Tri.characteristic A) .stable := by
  obtain ⟨hs,hc,hb,hd,e⟩ := h
  have hp : Positive (liftZ w.P) := by
    apply positive _ (liftZ w.L) (w.b : ℝ) (fun i => (w.d i : ℝ)) (by exact_mod_cast hb)
    · intro i
      exact_mod_cast hd i
    apply Matrix.ext
    intro i j
    have he := congrArg (fun z : ℤ => (z : ℂ)) (e i j).2.1
    by_cases hij : i = j <;>
      simpa [liftZ,Matrix.mul_apply,Matrix.one_apply,Matrix.diagonal_apply,ite_mul,
        smul_eq_mul,isum,List.sum_ofFn,hij] using he
  have he : (liftZ w.B)ᴴ * liftZ w.P + liftZ w.P * liftZ w.B =
      (-(w.c : ℂ)) • (1 : CM n) := by
    apply Matrix.ext
    intro i j
    have hh := congrArg (fun z : ℤ => (z : ℂ)) (e i j).2.2
    by_cases hij : i = j <;>
      simpa [liftZ,Matrix.mul_apply,Matrix.one_apply,smul_eq_mul,isum,List.sum_ofFn,hij] using hh
  intro z hz
  obtain ⟨x,hx,hm⟩ := Matrix.exists_mulVec_eq_zero_iff (M := Tri.pencil A z) |>.mpr hz
  have eq : (w.scale : ℂ) • Tri.pencil A z =
      ((w.scale : ℂ) * z) • (1 : CM n) - liftZ w.B := by
    apply Matrix.ext
    intro i j
    have hij := congrArg (fun q : ℚ => (q : ℂ)) (e i j).1
    by_cases hij' : i = j <;>
      simp [Tri.pencil,liftZ,smul_eq_mul,hij',mul_sub] at hij ⊢ <;> exact hij.symm
  have hh := congrArg (fun M : CM n => M *ᵥ x) eq
  dsimp only at hh
  rw [smul_mulVec,hm,smul_zero,sub_mulVec,smul_mulVec,one_mulVec] at hh
  have hn := eigen_negative _ _ (w.c : ℝ) (by exact_mod_cast hc) hp (by simpa using he)
    ((w.scale : ℂ) * z) x hx (sub_eq_zero.mp hh.symm).symm
  simp at hn
  exact neg_of_mul_neg_right hn (by exact_mod_cast hs.le)

def Certified (raw : String) (l : Label) : Prop :=
  ∃ rs : Tri.Rows, Tri.readRows raw = some rs ∧ Tri.square rs ∧
    (4 ≤ rs.length ∧ rs.length ≤ 10) ∧
    (∀ i j : Fin rs.length, rs[i.val][j.val]? = some (Tri.entries rs i j)) ∧
    l = .stable ∧ Means (Tri.characteristic (Tri.entries rs)) l

theorem sound (t : Batch.Table) (rs : Tri.Rows) (w : Witness rs.length)
    (hn : t ≠ []) (hs : ∀ r ∈ t, Batch.safe r)
    (hr : t.mapM (fun r => r.mapM Batch.number) = some rs)
    (hq : Tri.square rs) (hd : 4 ≤ rs.length ∧ rs.length ≤ 10)
    (hw : valid (Tri.entries rs) w)
    : Certified (Batch.render t) .stable :=
  ⟨rs,(Batch.parsed t hn hs).trans hr,hq,hd,Tri.entry_exact rs hq,rfl,stable _ w hw⟩
end
end Trusted.Lyap
