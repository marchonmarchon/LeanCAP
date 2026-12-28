import LeanCAP.Fold
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set Real
noncomputable section
namespace LeanCAP.Bratu

/-- Centered difference discretization of -u'' = λ exp u with zero boundary
values and spacing 1/3. Both interior unknowns are free. -/
def Sol (p : ℝ) (u : ℝ × ℝ) :=
  9*(2*u.1-u.2) = p*exp u.1 ∧ 9*(2*u.2-u.1) = p*exp u.2

def I := Icc (1/2:ℝ) (3/2)
def roots (p : ℝ) := {u : ℝ × ℝ | u.1 ∈ I ∧ u.2 ∈ I ∧ Sol p u}
def peak := 9*exp (-1)
def f (x : ℝ) := -9*x*exp (-x)
def d (x : ℝ) := 9*(x-1)*exp (-x)
def dd (x : ℝ) := 9*(2-x)*exp (-x)

theorem symmetric {x y p : ℝ} (hx : x ∈ I) (hy : y ∈ I) (sol : Sol p (x,y)) : x = y := by
  have ordered (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I)
      (ea : 9*(2*a-b) = p*exp a) (eb : 9*(2*b-a) = p*exp b) : a ≤ b := by
    by_contra! h
    have pos : 0 ≤ 9*(2*a-b) := by linarith [hb.1]
    have small : 9*(2*a-b) < 27 := by linarith [ha.2,hb.1]
    have t : 9*(2*a-b) * exp (b-a) = 9*(2*b-a) := by
      rw [ea,eb,mul_assoc,← Real.exp_add]
      ring_nf
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) pos,
      mul_lt_mul_of_pos_right small (sub_pos.mpr h)]
  exact le_antisymm (ordered x y hx hy sol.1 sol.2) (ordered y x hy hx sol.2 sol.1)

theorem classify (p : ℝ) (u : ℝ × ℝ) :
    u ∈ roots p ↔ u.1 ∈ I ∧ u.2 = u.1 ∧ f u.1 = -p := by
  rcases u with ⟨x,y⟩
  have eq (x : ℝ) : Sol p (x,x) ↔ f x = -p := by
    simp only [Sol,and_self,f,Real.exp_neg]
    rw [← div_eq_mul_inv,div_eq_iff (Real.exp_pos x).ne']
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hx,hy,s⟩
    have e : x = y := symmetric hx hy s
    subst y
    exact ⟨hx,rfl,(eq x).mp s⟩
  · rintro ⟨hx,e,h⟩
    change y = x at e
    subst y
    exact ⟨hx,hx,(eq x).mpr h⟩

theorem first (x : ℝ) : HasDerivAt f (d x) x := by
  convert (((hasDerivAt_id' x).const_mul (-9)).mul (hasDerivAt_id' x).neg.exp) using 1
  simp [d]; ring

theorem second (x : ℝ) : HasDerivAt d (dd x) x := by
  convert ((((hasDerivAt_id' x).sub_const 1).const_mul 9).mul (hasDerivAt_id' x).neg.exp) using 1
  simp [dd]; ring

theorem curvature (x : ℝ) (hx : x ∈ I) : 2*(1/4) ≤ dd x := by
  have m : (1:ℝ)/2 ≤ exp (-(1/2:ℝ)) := by linarith [Real.add_one_le_exp (-(1/2:ℝ))]
  have k : (1:ℝ)/8 ≤ exp (-x) := by
    have s := pow_le_pow_left₀ (by norm_num) m 3
    rw [← Real.exp_nat_mul] at s
    exact (show (1:ℝ)/8 = (1/2)^3 by norm_num).trans_le
      (s.trans (Real.exp_le_exp.mpr (by norm_num; linarith [hx.2])))
  unfold dd
  nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 2-x by linarith [hx.2]) (Real.exp_pos (-x)).le]

theorem scalar : Fold f (1/2) (3/2) 1 (1/16) := by
  obtain ⟨c,_,z,_,fold⟩ := quantitativeFold (a:=1/2) (b:=3/2) (k:=1/4)
    (by norm_num) (by norm_num) (fun t _ => first t) (fun t _ => second t)
    curvature (by unfold d; exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _))
    (by unfold d; exact mul_pos (by norm_num) (Real.exp_pos _))
  have e : c = 1 := by
    unfold d at z
    have a := (mul_eq_zero.mp z).resolve_right (Real.exp_pos _).ne'
    linarith
  subst c
  norm_num at fold
  exact fold

theorem fold :
    (∀ p > peak, roots p = ∅) ∧ roots peak = {((1,1) : ℝ × ℝ)} ∧
    ∀ p ∈ Ico (peak-1/16) peak, ∃ a ∈ Ico (1/2:ℝ) 1, ∃ b ∈ Ioc (1:ℝ) (3/2),
      roots p = {(a,a),(b,b)} := by
  have base : f 1 = -peak := by unfold f peak; ring
  refine ⟨?_,?_,?_⟩
  · intro p hp
    apply Set.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hx,_,e⟩ := (classify p u).mp hu
    linarith [scalar.lower _ hx]
  · ext u
    rw [classify,mem_singleton_iff]
    constructor
    · rintro ⟨hx,hy,e⟩
      have t := scalar.one _ hx (e.trans base.symm)
      exact Prod.ext t (hy.trans t)
    · rintro rfl
      exact ⟨by norm_num [I],rfl,base⟩
  · intro p hp
    obtain ⟨a,ha,b,hb,both⟩ := scalar.two (-p) ⟨by linarith [hp.2],by linarith [hp.1]⟩
    refine ⟨a,ha,b,hb,?_⟩
    ext u
    rw [classify,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨hx,hy,e⟩
      rcases (both _ hx).mp e with h|h
      · exact .inl (Prod.ext h (hy.trans h))
      · exact .inr (Prod.ext h (hy.trans h))
    · have l : a ∈ I := ⟨ha.1,by linarith [ha.2]⟩
      have r : b ∈ I := ⟨by linarith [hb.1],hb.2⟩
      rintro (rfl|rfl)
      · exact ⟨l,rfl,(both a l).mpr (.inl rfl)⟩
      · exact ⟨r,rfl,(both b r).mpr (.inr rfl)⟩

theorem nondegenerate : d 1 = 0 ∧ dd 1 = peak ∧ 0 < peak := by
  unfold d dd peak
  exact ⟨by ring,by ring,by positivity⟩
end LeanCAP.Bratu
