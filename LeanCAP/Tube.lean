import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
open Set Metric Function Filter Topology
namespace LeanCAP
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A fixed pseudo-arclength section in joint state-parameter space. -/
def sectionRoot (F : E → Y) (L : E →L[ℝ] ℝ) (s : ℝ) (x : E) :=
  F x = 0 ∧ L x = s

def step (F : E → Y) (L : E →L[ℝ] ℝ) (A : (Y × ℝ) →L[ℝ] E) (s : ℝ) (x : E) :=
  x - A (F x,L x - s)

structure Tube (F : E → Y) (L : E →L[ℝ] ℝ) (p : ℝ → E) (I : Set ℝ) (r : ℝ) where
  A : (Y × ℝ) →L[ℝ] E
  inj : Injective A
  pred : ContinuousOn p I
  radius : 0 < r
  q : NNReal
  small : q < 1
  residual : ∀ s ∈ I, dist (step F L A s (p s)) (p s) < (1-(q:ℝ))*r
  contract : ∀ s ∈ I, LipschitzOnWith q (step F L A s) (closedBall (p s) r)

variable {F : E → Y} {L : E →L[ℝ] ℝ} {p : ℝ → E} {I : Set ℝ} {r : ℝ}

structure Branch (F : E → Y) (L : E →L[ℝ] ℝ) (p : ℝ → E) (I : Set ℝ) (r : ℝ) where
  path : ℝ → E
  cont : ContinuousOn path I
  inside : ∀ s ∈ I, dist (path s) (p s) < r
  root : ∀ s ∈ I, sectionRoot F L s (path s)
  unique : ∀ s ∈ I, ∀ x ∈ closedBall (p s) r, sectionRoot F L s x → x = path s

omit [NormedSpace ℝ Y] in
theorem Branch.injective (B : Branch F L p I r) : InjOn B.path I := by
  intro s hs t ht e
  exact (B.root s hs).2.symm.trans ((congrArg L e).trans (B.root t ht).2)

theorem Tube.validate [CompleteSpace E] (C : Tube F L p I r) :
    Nonempty (Branch F L p I r) := by
  let T := step F L C.A
  have pos : 0 < 1-(C.q:ℝ) := sub_pos.mpr (show (C.q:ℝ) < 1 from C.small)
  have iff (s x) : T s x = x ↔ sectionRoot F L s x := by
    change x - C.A (F x,L x-s) = x ↔ _
    rw [sub_eq_self, ← map_zero C.A, C.inj.eq_iff]
    simp [sectionRoot,Prod.ext_iff,sub_eq_zero]
  have lip (s) (hs : s ∈ I) (x) (hx : x ∈ closedBall (p s) r) (y) (hy : y ∈ closedBall (p s) r) :
      dist (T s x) (T s y) ≤ (C.q:ℝ)*dist x y :=
    (C.contract s hs).dist_le_mul x hx y hy
  have maps (s) (hs : s ∈ I) (x) (hx : x ∈ closedBall (p s) r) : dist (T s x) (p s) < r := by
    have h := lip s hs x hx _ (mem_closedBall_self C.radius.le)
    have e : dist (T s (p s)) (p s) < (1-(C.q:ℝ))*r := C.residual s hs
    linarith [dist_triangle (T s x) (T s (p s)) (p s),
      mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) C.q.coe_nonneg]
  have ex (s : ℝ) : ∃ x : E, s ∈ I → x ∈ closedBall (p s) r ∧ T s x = x := by
    by_cases hs : s ∈ I
    · have h : MapsTo (T s) (closedBall (p s) r) (closedBall (p s) r) :=
        fun x hx => mem_closedBall.mpr (maps s hs x hx).le
      have k : ContractingWith C.q (MapsTo.restrict (T s) _ _ h) :=
        ⟨C.small,LipschitzWith.of_dist_le_mul (fun x y => lip s hs x x.property y y.property)⟩
      obtain ⟨x,hx,e,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete h k
        (mem_closedBall_self C.radius.le) (edist_ne_top _ _)
      exact ⟨x,fun _ => ⟨hx,e⟩⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose u hu using ex
  have inner (s) (hs : s ∈ I) : dist (u s) (p s) < r := by
    simpa only [(hu s hs).2] using maps s hs _ (hu s hs).1
  have est (s) (hs : s ∈ I) (x) (hx : x ∈ closedBall (p s) r) :
      (1-(C.q:ℝ))*dist (u s) x ≤ dist (T s x) x := by
    have h := lip s hs _ (hu s hs).1 x hx
    rw [(hu s hs).2] at h
    linarith [dist_triangle (u s) (T s x) x]
  refine ⟨⟨u,?_,inner,fun s hs => (iff _ _).mp (hu s hs).2,?_⟩⟩
  · intro s hs
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have near : ∀ᶠ t in 𝓝[I] s, dist (u s) (p t) < r := ((continuousWithinAt_const (b := u s)).dist (C.pred s hs)).eventually
      (gt_mem_nhds (inner s hs))
    have ct : Continuous (fun t => T t (u s)) :=
      continuous_const.sub (C.A.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))
    have lim := (ct.tendsto s).mono_left (nhdsWithin_le_nhds (s := I))
    rw [(hu s hs).2] at lim
    filter_upwards [self_mem_nhdsWithin,near,Metric.tendsto_nhds.mp lim _ (mul_pos pos he)] with t ht hmem hdist
    exact lt_of_mul_lt_mul_left ((est t ht _ (mem_closedBall.mpr (le_of_lt hmem))).trans_lt hdist) pos.le
  · intro s hs x hx h
    have e := est s hs x hx
    rw [(iff _ _).mpr h,dist_self] at e
    exact (dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right e pos) dist_nonneg)).symm

theorem jacobianTest {T : E → E} {D : E → E →L[ℝ] E} {x : E} {q : NNReal}
    (diff : ∀ z ∈ closedBall x r, HasFDerivAt T (D z) z)
    (bound : ∀ z ∈ closedBall x r, ‖D z‖₊ ≤ q) :
    LipschitzOnWith q T (closedBall x r) :=
  (convex_closedBall x r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun z hz => (diff z hz).hasFDerivWithinAt) bound
end LeanCAP
