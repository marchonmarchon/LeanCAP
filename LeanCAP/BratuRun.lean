import LeanCAP.Bratu
import LeanCAP.Run
open Set Metric Real
noncomputable section
namespace LeanCAP.Bratu
abbrev E := ℝ × ℝ
def graph (s : ℝ) : E := (s,-f s)
def residual (z : E) := z.2 + f z.1
def L := ContinuousLinearMap.fst ℝ ℝ ℝ

theorem graphRoot (t : ℝ) : residual (graph t) = 0 := by simp [residual,graph]
theorem graphEq (z : E) (h : residual z = 0) : z = graph z.1 :=
  Prod.ext rfl (eq_neg_of_add_eq_zero_left h)

theorem physical (z : E) (h : residual z = 0) : Sol z.2 (z.1,z.1) := by
  have a : z.2 = -f z.1 := eq_neg_of_add_eq_zero_left h
  have e : 9*(2*z.1-z.1) = z.2 * exp z.1 := by
    rw [a,f,Real.exp_neg]
    field_simp
    ring
  exact ⟨e,e⟩

def chart : Branch residual L graph univ 1 where
  path := graph
  cont := by unfold graph f; fun_prop
  root := fun t _ => ⟨graphRoot t,rfl⟩
  inside := by intros; rw [dist_self]; norm_num
  unique := by
    intro t _ z _ h
    have e : z.1 = t := h.2
    exact (graphEq z h.1).trans (congrArg graph e)

def cap (t : ℝ) : ℝ := if t < 1 then 3/8 else 3/4
def size (t : ℝ) : ℝ := if t < 1 then 1/4 else 1/2

def policy (z : E) (hz : residual z = 0) : Run.Plan residual z where
  L := L
  p := graph
  I := univ
  r := 1
  B := chart
  k := 1
  nk := one_ne_zero
  trial := 1
  cap := cap z.1
  ht := zero_lt_one
  hc := by unfold cap; split <;> norm_num
  near := by
    change dist z (graph z.1) ≤ 1
    rw [← graphEq z hz,dist_self]; norm_num
  span := fun _ _ => mem_univ _

theorem accepted {h t : ℝ} (fit : Run.Accepted 1 (cap t) h) : h = size t := by
  obtain ⟨n,rfl,_,lt,bad⟩ := fit
  have le : n ≤ 2 := by
    by_contra! e
    have k := bad 2 e
    unfold cap at k
    split at k <;> norm_num at k
  have alt : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  unfold cap at lt bad
  unfold size
  rcases alt with rfl|rfl|rfl
  · split at lt <;> norm_num at lt
  · by_cases he : t < 1
    · rw [if_pos he] at lt; norm_num at lt
    · rw [if_neg he]; norm_num
  · have u := bad 1 (by decide)
    by_cases he : t < 1
    · rw [if_pos he]; norm_num
    · rw [if_neg he] at u; norm_num at u

def knot : ℕ → ℝ
  | 0 => 1/2
  | n+1 => knot n + size (knot n)

theorem trace (N : ℕ) :
    ∃ A : Arc residual (1/2) (knot N),
      (∀ i ≤ N, A.path (knot i) = graph (knot i)) ∧
      (∀ i < N, Run.Segment residual A.path (knot i) (knot (i+1))) ∧
      ∀ t ∈ Icc (1/2) (knot N), Sol (A.path t).2 ((A.path t).1,(A.path t).1) := by
  let ok := fun (i : ℕ) (t : ℝ) (z : E) => t = knot i ∧ z = graph t
  have step (i : ℕ) (_ : i < N) (t : ℝ) (z : E) (hz : residual z = 0) (o : ok i t z) :
      ∃ P : Run.Plan residual z, ∀ h, Run.Accepted P.trial P.cap h →
        ok (i+1) (t+h) (P.atStep h) := by
    refine ⟨policy z hz,?_⟩
    intro h fit
    have e : h = size z.1 := accepted fit
    exact ⟨by rw [knot,e,o.2,o.1]; rfl,by
      change graph (z.1+1*h) = graph (t+h)
      rw [o.2,one_mul]; rfl⟩
  obtain ⟨u,A,_,_,endpt,_,all⟩ := Run.continueN residual ok _ _ (graphRoot (1/2)) ⟨rfl,rfl⟩ N step
  have atK (i) (hi : i ≤ N) : ok i (u i) (A.path (u i)) := by
    rcases hi.eq_or_lt with e|e
    · subst i; exact endpt
    · exact (all i e).2.2.2.1
  have time (i) (hi : i ≤ N) : u i = knot i := (atK i hi).1
  rw [← time N le_rfl]
  refine ⟨A,?_,?_,fun t ht => physical _ (A.root t ht)⟩
  · intro i hi
    rw [← time i hi]
    exact (atK i hi).2
  · intro i hi
    rw [← time i hi.le,← time (i+1) hi]
    exact (all i hi).2.2.2.2

theorem crossing :
    (∃ A : Arc residual (1/2) (3/2), A.path 1 = (1,peak) ∧
      (∀ t ∈ I, Sol (A.path t).2 ((A.path t).1,(A.path t).1)) ∧
      Run.Segment residual A.path (1/2) (3/4) ∧
      Run.Segment residual A.path (3/4) 1 ∧
      Run.Segment residual A.path 1 (3/2)) ∧
    roots peak = {((1,1) : ℝ × ℝ)} ∧
    (∀ p > peak, roots p = ∅) ∧
    ∀ p ∈ Ico (peak-1/16) peak, ∃ a ∈ Ico (1/2:ℝ) 1, ∃ b ∈ Ioc (1:ℝ) (3/2),
      roots p = {(a,a),(b,b)} := by
  refine ⟨?_,fold.2.1,fold.1,fold.2.2⟩
  have k : knot 3 = 3/2 := by norm_num [knot,size]
  rw [← k]
  obtain ⟨A,h,g,m⟩ := trace 3
  have e := h 2 (by decide)
  have a := g 0 (by decide)
  have b := g 1 (by decide)
  have c := g 2 (by decide)
  have k1 : knot 1 = 3/4 := by norm_num [knot,size]
  have k2 : knot 2 = 1 := by norm_num [knot,size]
  rw [k2] at e
  rw [show 0+1 = (1:ℕ) from rfl,k1] at a
  rw [show 1+1 = (2:ℕ) from rfl,k1,k2] at b
  rw [k2] at c
  refine ⟨A,e.trans ?_,?_,a,b,c⟩
  · simp [graph,f,peak]
  · intro t ht
    exact m t (by rw [k]; exact ht)
end LeanCAP.Bratu
