import LeanCAP.Dynamics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

noncomputable section
namespace GlobalCheck
open LeanCAP.Dynamics Real
set_option maxHeartbeats 2400000

-- The coordinate change (u,v) ↦ (u,v+c u²) has an explicit inverse.
def gain (k h s : ℝ) := exp (-k*s)/(1+h*s)
def amp (a b s : ℝ) := a+b*s-s^2
def drift (a b k h s : ℝ) := 2*s*gain k h s*amp a b s
def radius (c x y : ℝ) := x^2+(y-c*x^2)^2
def U (a b k h c w x y : ℝ) :=
  gain k h (radius c x y)*amp a b (radius c x y)*x-w*(y-c*x^2)
def V (a b k h c w x y : ℝ) :=
  w*x+gain k h (radius c x y)*amp a b (radius c x y)*(y-c*x^2)+
    2*c*x*U a b k h c w x y

theorem radialEquation (a b k h c w x y : ℝ) :
    2*x*U a b k h c w x y +
    2*(y-c*x^2)*(V a b k h c w x y-2*c*x*U a b k h c w x y) =
    drift a b k h (radius c x y) := by
  unfold V U drift radius; ring

theorem orbit (a b k h c w s : ℝ) (hs : 0<s) (hw : 0<w) (hz : amp a b s=0) :
    ∃ X Y : ℝ → ℝ, X 0 ≠ X (π/w) ∧ Function.Periodic X (2*π/w) ∧
      Function.Periodic Y (2*π/w) ∧ ∀ t, radius c (X t) (Y t)=s ∧
      HasDerivAt X (U a b k h c w (X t) (Y t)) t ∧
      HasDerivAt Y (V a b k h c w (X t) (Y t)) t := by
  obtain ⟨T,_,tw,X,Z,ne,px,pz,sol⟩ :=
    LeanCAP.Dynamics.cycle s 1 hs one_pos (fun _ => 0) (fun _ => w) hw
  change T*w=2*π at tw
  have tval : T = 2*π/w := (eq_div_iff hw.ne').mpr tw
  subst T
  rw [show 2*π/w/2=π/w by ring] at ne
  refine ⟨X,fun t => Z t+c*X t^2,ne,px,?_,?_⟩
  · intro t; simp only [px t,pz t]
  intro t
  obtain ⟨r,dx,dz⟩ := sol t
  rw [div_one] at r
  have er : radius c (X t) (Z t+c*X t^2)=s := by
    unfold radius; rw [add_sub_cancel_right,r]
  have ux : U a b k h c w (X t) (Z t+c*X t^2) = -w*Z t := by
    unfold U; rw [er,hz,add_sub_cancel_right]; ring
  simp only [fx,fy,zero_mul,zero_sub,zero_add,add_zero] at dx dz
  refine ⟨er,?_,?_⟩
  · rw [ux,neg_mul]; exact dx
  · unfold V
    rw [er,hz,ux]
    convert dz.add (((dx.pow 2).const_mul c)) using 1 <;> (try funext u) <;> simp <;> ring

def rate (b k h s : ℝ) := 2*s*gain k h s*(b-2*s)
theorem transverse (a b k h s T : ℝ) (hs : 0<s) (hh : 0≤h) (hz : amp a b s=0) :
    HasDerivAt (drift a b k h) (rate b k h s) s ∧
    ∃ R : ℝ → ℝ, R 0=1 ∧ (∀ t, HasDerivAt R (rate b k h s*R t) t) ∧
      R T=exp (rate b k h s*T) := by
  have hd : 1+h*s ≠ 0 := by positivity
  have dg := (((hasDerivAt_id' s).const_mul (-k)).exp).div
    (((hasDerivAt_id' s).const_mul h).const_add 1) hd
  have da : HasDerivAt (amp a b) (b-2*s) s := by
    unfold amp
    convert ((((hasDerivAt_id' s).const_mul b).const_add a).sub
      ((hasDerivAt_id' s).pow 2)) using 1 <;> (try funext u) <;> simp <;> ring
  refine ⟨?_,fun t => exp (rate b k h s*t),by simp,?_,rfl⟩
  · unfold drift rate gain
    convert ((((hasDerivAt_id' s).const_mul 2).mul dg).mul da) using 1 <;>
      (try funext u) <;> simp [hz] <;> ring
  · intro t
    convert ((hasDerivAt_id' t).const_mul (rate b k h s)).exp using 1 <;> simp [mul_comm]

theorem branches (b s : ℝ) : amp (s^2-b*s) b s=0 := by unfold amp; ring
theorem doubleRoot (b s : ℝ) : amp (-(b^2)/4) b s= -(s-b/2)^2 := by
  unfold amp; ring
theorem splitRoots (b e s : ℝ) :
    amp (e^2-b^2/4) b s=0 ↔ s=b/2-e ∨ s=b/2+e := by
  rw [show amp (e^2-b^2/4) b s=(b/2-e-s)*(s-(b/2+e)) by unfold amp; ring]
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero,eq_comm (a := b/2-e)]
