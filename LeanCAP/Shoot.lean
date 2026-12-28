import LeanCAP.Stencil
import LeanCAP.Banach
open Set
noncomputable section
namespace LeanCAP.B16
def step (p : ℝ) (a b : Node ℝ) : Node ℝ :=
  let e := Real.exp b.u
  let m := p*e
  ⟨b.u+b.u-a.u-m,b.v+b.v-a.v-m*b.v,
   b.w+b.w-a.w-m*(b.w+b.v*b.v),b.z+b.z-a.z-(e+m*b.z)⟩

def shoot (a p : ℝ) : ℕ → Node ℝ
  | 0 => ⟨0,0,0,0⟩
  | 1 => ⟨a,1,0,0⟩
  | n+2 => step p (shoot a p n) (shoot a p (n+1))

def R (a p : ℝ) := (shoot a p 17).u
def V (a p : ℝ) := (shoot a p 17).v
def W (a p : ℝ) := (shoot a p 17).w
def Z (a p : ℝ) := (shoot a p 17).z

theorem continuousU (i : ℕ) : Continuous (fun z : ℝ × ℝ => (shoot z.1 z.2 i).u) := by
  induction i using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_fst
  | more n h k =>
    simp only [shoot,step]
    exact ((k.add k).sub h).sub (continuous_snd.mul k.rexp)

theorem derivatives (a p : ℝ) (i : ℕ) :
    HasDerivAt (fun t => (shoot t p i).u) (shoot a p i).v a ∧
    HasDerivAt (fun t => (shoot t p i).v) (shoot a p i).w a ∧
    HasDerivAt (fun t => (shoot a t i).u) (shoot a p i).z p := by
  induction i using Nat.twoStepInduction with
  | zero => exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | one => exact ⟨hasDerivAt_id' _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | more n h k =>
    obtain ⟨u,v,z⟩ := h
    obtain ⟨U,B,C⟩ := k
    have e := U.exp.const_mul p
    simp only [shoot,step]
    refine ⟨?_,?_,?_⟩
    · convert ((U.add U).sub u).sub e using 1
      ring
    · convert ((B.add B).sub v).sub (e.mul B) using 1
      ring
    · convert ((C.add C).sub z).sub ((hasDerivAt_id' p).mul C.exp) using 1
      ring

/-- Every interior residual, with only the initial Dirichlet boundary prescribed. -/
def Interior (p : ℝ) (u : ℕ → ℝ) :=
  u 0 = 0 ∧ ∀ i < 16, 289*(2*u (i+1)-u i-u (i+2)) = p*Real.exp (u (i+1))

theorem stencil (a p : ℝ) : Interior (289*p) (fun i => (shoot a p i).u) := by
  refine ⟨rfl,?_⟩
  intro i _
  simp only [shoot,step]; ring

theorem unique {u : ℕ → ℝ} {p : ℝ} (h : Interior (289*p) u) (i : ℕ) (hi : i ≤ 17) :
    u i = (shoot (u 1) p i).u := by
  induction i using Nat.twoStepInduction with
  | zero => exact h.1
  | one => rfl
  | more i l r =>
    have t := h.2 i (by omega)
    rw [l (by omega),r (by omega)] at t
    simp only [shoot,step]; linarith

end LeanCAP.B16
