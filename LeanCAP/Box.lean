import LeanCAP.Tube
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
open Set Metric Function
namespace LeanCAP.Box
abbrev V (n : ℕ) := Fin n → ℝ
variable {n : ℕ} {r a b l k : ℝ} {f g : V n → ℝ}

structure Bound (r : ℝ) (f : V n → ℝ) (a l : ℝ) : Prop where
  pos : 0 ≤ a
  val : ∀ x ∈ closedBall (0 : V n) r, |f x| ≤ a
  lip : ∀ x ∈ closedBall (0 : V n) r, ∀ y ∈ closedBall (0 : V n) r,
    |f x - f y| ≤ l * dist x y

theorem coord (hr : 0 ≤ r) (i : Fin n) : Bound r (fun x => x i) r 1 := by
  refine ⟨hr,?_,?_⟩
  · intro x hx
    simpa [Real.dist_eq] using (dist_le_pi_dist x 0 i).trans (mem_closedBall.mp hx)
  · intro x _ y _
    simpa only [one_mul,← Real.dist_eq] using dist_le_pi_dist x y i

theorem konst (r c : ℝ) : Bound (n := n) r (fun _ => c) |c| 0 :=
  ⟨abs_nonneg _,fun _ _ => le_rfl,by intros; simp⟩

theorem Bound.plus (u : Bound r f a l) (v : Bound r g b k) :
    Bound r (fun x => f x + g x) (a+b) (l+k) := by
  refine ⟨add_nonneg u.pos v.pos,fun x hx => (abs_add_le _ _).trans
    (add_le_add (u.val x hx) (v.val x hx)),?_⟩
  intro x hx y hy
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (u.lip x hx y hy) (v.lip x hx y hy))

theorem Bound.times (u : Bound r f a l) (v : Bound r g b k) :
    Bound r (fun x => f x * g x) (a*b) (a*k+b*l) := by
  refine ⟨mul_nonneg u.pos v.pos,?_,?_⟩
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul (u.val x hx) (v.val x hx) (abs_nonneg _) u.pos
  · intro x hx y hy
    rw [show f x*g x-f y*g y = f x*(g x-g y)+g y*(f x-f y) by ring,
      add_mul,mul_assoc,mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul (u.val x hx) (v.lip x hx y hy) (abs_nonneg _) u.pos
    · exact mul_le_mul (v.val y hy) (u.lip x hx y hy) (abs_nonneg _) v.pos

theorem Bound.relax (u : Bound r f a l) (ha : a ≤ b) (hl : l ≤ k) : Bound r f b k :=
  ⟨u.pos.trans ha,fun x hx => (u.val x hx).trans ha,fun x hx y hy =>
    (u.lip x hx y hy).trans (mul_le_mul_of_nonneg_right hl dist_nonneg)⟩

theorem solve {F T : V n → V n} {c : V n} {q : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (small : q < 1)
    (eq : ∀ z, T z = z ↔ F (z+c) = 0)
    (rows : ∀ i, Bound r (fun z => T z i) r q) :
    ∃! x, x ∈ closedBall c r ∧ F x = 0 := by
  let S := closedBall (0 : V n) r
  have maps : MapsTo T S S := by
    intro z hz
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => (Real.norm_eq_abs _).trans_le ((rows i).val z hz)
  have con : ContractingWith ⟨q,hq⟩ (maps.restrict T S S) := by
    refine ⟨small,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x.val) (T y.val) ≤ q * dist x.val y.val
    apply (dist_pi_le_iff (mul_nonneg hq dist_nonneg)).mpr
    intro i
    rw [Real.dist_eq]
    exact (rows i).lip _ x.property _ y.property
  obtain ⟨z,hz,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    maps con (mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨z+c,⟨?_,(eq z).mp hfix⟩,?_⟩
  · simpa [S,mem_closedBall,dist_eq_norm] using hz
  · rintro x ⟨hx,fx⟩
    have hm : x-c ∈ S := by simpa [S,mem_closedBall,dist_eq_norm] using hx
    have he : T (x-c) = x-c := (eq _).mpr (by simpa using fx)
    have h : (⟨x-c,hm⟩ : S) = ⟨z,hz⟩ := con.fixedPoint_unique'
      (Subtype.ext he) (Subtype.ext hfix)
    exact sub_eq_iff_eq_add.mp (congrArg Subtype.val h)
end LeanCAP.Box
