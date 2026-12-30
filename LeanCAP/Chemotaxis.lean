import LeanCAP.Spectral

noncomputable section
namespace LeanCAP.Chemotaxis
open LeanCAP.Spectral
set_option maxHeartbeats 1200000

def activator (e u v w : ℝ) := 2200*((1+u)/5-v+e*v^2*w)
def inhibitor (e u v w : ℝ) := 2200*((1+u)/5-e*v^2*w)
def W (e : ℝ) := 5/(8*e)

theorem equilibrium (e : ℝ) (he : 0 < e) :
    activator e 1 (4/5) (W e) = 0 ∧ inhibitor e 1 (4/5) (W e) = 0 := by
  unfold activator inhibitor W
  constructor <;> field_simp <;> ring

theorem jacobian (e : ℝ) (he : 0 < e) (x y z : ℝ) :
    HasDerivAt (fun t => activator e (1+t*x) (4/5+t*y) (W e+t*z))
      (440*x + 1408*e*z) 0 ∧
    HasDerivAt (fun t => inhibitor e (1+t*x) (4/5+t*y) (W e+t*z))
      (440*x - 2200*y - 1408*e*z) 0 := by
  have dx := (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id' (0:ℝ)).mul_const x)
  have dy := (hasDerivAt_const (0:ℝ) (4/5:ℝ)).add ((hasDerivAt_id' (0:ℝ)).mul_const y)
  have dz := (hasDerivAt_const (0:ℝ) (W e)).add ((hasDerivAt_id' (0:ℝ)).mul_const z)
  have base := ((hasDerivAt_const (0:ℝ) (1:ℝ)).add dx).div_const 5
  have term := ((dy.pow 2).const_mul e).mul dz
  constructor
  · convert (((base.sub dy).add term).const_mul (2200:ℝ)) using 1;
      simp [W, Pi.pow_apply]; field_simp; ring
  · convert ((base.sub term).const_mul (2200:ℝ)) using 1;
      simp [W, Pi.pow_apply]; field_simp; ring

theorem difference (e : ℝ) (he : 0 < e) :
    2200*(-1+2*(4/5)*W e) = 2200*(1/e-1) ∧
    -2*2200*(4/5)*W e = -2200/e ∧
    (2200*(1/e-1) = 0 ↔ e = 1) := by
  unfold W
  refine ⟨by field_simp; ring, by field_simp; ring, ?_⟩
  constructor <;> intro h
  · field_simp at h
    linarith
  · rw [h]; norm_num

/-- q is the squared frequency. The archived version uses j = 1/e. -/
def mode (e j h q : ℝ) := det3 (-q) (h*q) 0 440
  (2200*(j-1)-q) (1408*e) 440 (-2200*j) (-1408*e-q)

def A (T s : ℝ) := 3*s-T
def B (L T s H : ℝ) := 3*s^2-2*T*s+2200*L-H
def C (L T s H : ℝ) := s^3-T*s^2+2200*L*s-H*(s+2*L)

def Below (p : ℂ → ℂ) (r : ℝ) := ∀ z, p z = 0 → z.re ≤ r

theorem criterion (e j h q r : ℝ) :
    Below (mode e j h q) r ↔
    let L := 1408*e
    let T := 2200*(j-1)-L
    let s := q+r
    let H := 440*h*q
    0 ≤ A T s ∧ 0 ≤ B L T s H ∧ 0 ≤ C L T s H ∧ C L T s H ≤ A T s*B L T s H := by
  let L := 1408*e
  let T := 2200*(j-1)-L
  let s := q+r
  let H := 440*h*q
  have eq : (fun z : ℂ => mode e j h q (z+r)) =
      cubic (A T s) (B L T s H) (C L T s H) := by
    funext z
    unfold mode det3 cubic A B C T L s H
    push_cast
    ring
  unfold Below
  rw [← shift, eq]
  exact hurwitz _ _ _

theorem homogeneous (e : ℝ) (he : 0 < e) (h : ℝ) :
    Below (mode e 1 h 0) 0 ∧ mode e 1 h 0 0 = 0 := by
  constructor
  · rw [criterion]; norm_num [A,B,C]; repeat' first | constructor | positivity
  · simp [mode,det3]

theorem archived (h : ℝ) : ∃ z, mode (1/20) 20 h 0 z = 0 ∧ 41000 < z.re := by
  have n : ¬ Below (mode (1/20) 20 h 0) 41000 := by
    rw [criterion]; norm_num [A,B,C]
  unfold Below at n
  push Not at n
  exact n

theorem upper20 (q : ℝ) (hq : 0 ≤ q) :
    Below (mode (1/20) 1 20 q) 2300 := by
  rw [criterion]
  dsimp [A,B,C]
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg q]
  · linarith [mul_nonneg (sq_nonneg (q-2100)) (show 0 ≤ q+11852/5 by linarith)]
  · linarith [sq_nonneg q, pow_nonneg hq 3]

theorem upper5 (q : ℝ) (hq : 0 ≤ q) :
    Below (mode 1 1 5 q) 400 := by
  rw [criterion]
  dsimp [A,B,C]
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg q]
  · linarith [mul_nonneg (sq_nonneg (q-800)) (show 0 ≤ q+2008 by linarith)]
  · linarith [sq_nonneg q, pow_nonneg hq 3]

theorem lower20 : ∃ z, mode 1 1 20 (50^2) z = 0 ∧ 2400 < z.re := by
  have n : ¬ Below (mode 1 1 20 (50^2)) 2400 := by rw [criterion]; norm_num [A,B,C]
  unfold Below at n
  push Not at n
  exact n

theorem lower5 : ∃ z, mode (1/20) 1 5 (25^2) z = 0 ∧ 500 < z.re := by
  have n : ¬ Below (mode (1/20) 1 5 (25^2)) 500 := by rw [criterion]; norm_num [A,B,C]
  unfold Below at n
  push Not at n
  exact n

/-- With no chemotaxis, no nonnegative squared frequency has growing modes. -/
theorem noTaxis (e q : ℝ) (he : 0 < e) (hq : 0 ≤ q) :
    Below (mode e 1 0 q) 0 := by
  rw [criterion]
  dsimp [A,B,C]
  refine ⟨?_, ?_, ?_, sub_nonneg.mp ?_⟩ <;> ring_nf <;> positivity

/-- At two sampled comparison points, the ordering reverses.
The upper bounds include *all* nonnegative squared frequencies. -/
theorem reversal :
    (∃ z, mode (1/20) 1 5 (25^2) z = 0 ∧
      ∀ q ≥ 0, ∀ w, mode 1 1 5 q w = 0 → w.re + 100 < z.re) ∧
    (∃ z, mode 1 1 20 (50^2) z = 0 ∧
      ∀ q ≥ 0, ∀ w, mode (1/20) 1 20 q w = 0 → w.re + 100 < z.re) := by
  obtain ⟨z,hz,h⟩ := lower5
  obtain ⟨t,ht,g⟩ := lower20
  refine ⟨⟨z,hz,?_⟩,⟨t,ht,?_⟩⟩
  · intro q hq w hw
    linarith [upper5 q hq w hw]
  · intro q hq w hw
    linarith [upper20 q hq w hw]

/-- At chi = 4, weak coupling wins both comparisons in the same
linear model. This is a statement about spectra, not trajectories. -/
theorem lowChi :
    (∃ z, mode (1/100) 1 4 (21^2) z = 0 ∧
      ∀ q ≥ 0, ∀ w, mode (1/10) 1 4 q w = 0 → w.re + 40 < z.re) ∧
    (∃ z, mode (1/10) 1 4 (24^2) z = 0 ∧
      ∀ q ≥ 0, ∀ w, mode 1 1 4 q w = 0 → w.re + 140 < z.re) := by
  have n : ¬ Below (mode (1/100) 1 4 (21^2)) 420 := by
    rw [criterion]; norm_num [A,B,C]
  have m : ¬ Below (mode (1/10) 1 4 (24^2)) 350 := by
    rw [criterion]; norm_num [A,B,C]
  unfold Below at n m
  push Not at n m
  obtain ⟨z,hz,h⟩ := n
  obtain ⟨t,ht,g⟩ := m
  refine ⟨⟨z,hz,?_⟩,⟨t,ht,?_⟩⟩
  · intro q hq w hw
    have bound : Below (mode (1/10) 1 4 q) 380 := by
      rw [criterion]
      dsimp [A,B,C]
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · nlinarith [sq_nonneg q]
      · linarith [mul_nonneg (sq_nonneg (q-530)) (show 0 ≤ q+2904/5 by linarith)]
      · linarith [sq_nonneg q, pow_nonneg hq 3]
    linarith [bound w hw]
  · intro q hq w hw
    have bound : Below (mode 1 1 4 q) 210 := by
      rw [criterion]
      dsimp [A,B,C]
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · nlinarith [sq_nonneg q]
      · linarith [mul_nonneg (sq_nonneg (q-630)) (show 0 ≤ q+1538 by linarith)]
      · linarith [sq_nonneg q, pow_nonneg hq 3]
    linarith [bound w hw]
end LeanCAP.Chemotaxis
