import LeanCAP.Stitch
import LeanCAP.Engine
import LeanCAP.Cached
import Mathlib.Topology.Connected.Basic
namespace LeanCAP.Atlas
open Cert Fixed Sparse Metric Set PAL Function
variable {n : ℕ}

structure Chart (n : ℕ) where
  phase : Code (n+1)
  p : Piece n

def graph (f : Model n) (a : Chart n) : Sys (n+1) :=
  fun i => if h : i.val < n then f ⟨i.val,h⟩ else a.phase
def good (f : Model n) (a : Chart n) := test (graph f a) a.p

def rows (C : Piece n) (r : Fin (n+1) → Box) (J : Fin (n+1) → Fin (n+1) → Box) :=
  decide (0 < C.d.r) && decide (C.lo < C.hi) &&
  allF (fun i => decide (4*mag (dot (C.d.B i) fun k => some (shifted C r k)) ≤ C.d.r) &&
    decide (2*(List.ofFn fun j => mag (sub (point (if i = j then 1 else 0))
      (dot (C.d.B i) fun k => some (J k j)))).sum ≤ D))

theorem cachedTest {G : Sys (n+1)} {C : Piece n}
    {r : Fin (n+1) → Box} {J : Fin (n+1) → Fin (n+1) → Box}
    (ok : tableOK G C.d r J = true) (h : rows C r J = true) : test G C = true := by
  have t (k : Fin (n+1)) := (iff_of_eq (Bool.and_eq_true _ _)).mp (all_true ok k)
  have v (k : Fin (n+1)) := of_decide_eq_true (t k).1
  have w (k j : Fin (n+1)) := of_decide_eq_true (all_true (t k).2 j)
  simp only [test,rows,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  refine ⟨⟨h.1,every fun k => ?_⟩,?_⟩
  · simp only [v,w,Option.isSome_some,Bool.true_and]
    exact every fun _ => rfl
  · simpa only [defect,w,v,Option.getD_some] using h.2

def inside (X : Fin (n+1) → Box) (a : Chart n) :=
  let b := a.phase.box X
  b.isSome && decide (a.p.lo < (b.getD (point 0)).l) &&
    decide ((b.getD (point 0)).h < a.p.hi) &&
    allF (fun i => decide ((wide a.p.d i).l ≤ (X i).l) &&
      decide ((X i).h ≤ (wide a.p.d i).h))

noncomputable section
def zeros (f : Model n) (x : Vec (n+1)) := ∀ i, (f i).real.eval x = 0
def arc (f : Model n) (a : Chart n) : Set (Vec (n+1)) :=
  {x | zeros f x ∧ x ∈ inBox a.p ∧ a.phase.real.eval x ∈ span a.p}

variable {f : Model n} {a b : Chart n}
theorem sectionEq (x : Vec (n+1)) (s : ℝ) :
    sys (graph f a) x = target n s ↔ zeros f x ∧ a.phase.real.eval x = s := by
  constructor
  · intro e
    refine ⟨fun i => ?_,?_⟩
    · simpa [graph,sys,i.isLt,target,Formula.axis,Fin.castSucc_ne_last] using congrFun e i.castSucc
    · simpa [graph,sys,target,Formula.axis] using congrFun e (Fin.last n)
  · rintro ⟨h,t⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [graph,sys,target,Formula.axis,t]
    · simpa [graph,sys,j.isLt,target,Formula.axis,Fin.castSucc_ne_last] using h j

theorem contain {X : Fin (n+1) → Box} {x : Vec (n+1)}
    (ok : inside X a = true) (hx : ∀ i, Holds (X i) (x i)) :
    x ∈ inBox a.p ∧ a.phase.real.eval x ∈ Ioo (dec a.p.lo) (dec a.p.hi) := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have e := box_ok (f := a.phase) hx ok.1.1.1
  refine ⟨?_,(div_lt_div_of_pos_right (by exact_mod_cast ok.1.1.2 :
    (a.p.lo:ℝ) < ((a.phase.box X).getD (point 0)).l) dp).trans_le e.1,
    e.2.trans_lt (div_lt_div_of_pos_right (by exact_mod_cast ok.1.2 :
    (((a.phase.box X).getD (point 0)).h:ℝ) < a.p.hi) dp)⟩
  have bound (i : Fin (n+1)) : dist (x i) (center a.p.d i) ≤ dec a.p.d.r := by
    obtain ⟨l,h⟩ := (iff_of_eq (Bool.and_eq_true _ _)).mp (all_true ok.2 i)
    have lo : ((wide a.p.d i).l:ℝ) ≤ (X i).l := by exact_mod_cast of_decide_eq_true l
    have hi : ((X i).h:ℝ) ≤ (wide a.p.d i).h := by exact_mod_cast of_decide_eq_true h
    have v : Holds (wide a.p.d i) (x i) :=
      ⟨(div_le_div_of_nonneg_right lo dp.le).trans (hx i).1,
        (hx i).2.trans (div_le_div_of_nonneg_right hi dp.le)⟩
    simp only [Holds,val,Interval.Has,wide,Int.cast_add,Int.cast_sub,add_div,sub_div] at v
    rw [Real.dist_eq,abs_le]
    unfold Cert.center dec
    constructor <;> linarith
  exact mem_closedBall.mpr ((dist_pi_le_iff (dist_nonneg.trans (bound 0))).mpr bound)

theorem traces (h : good f a = true) :
    ∃ u, Tracks (graph f a) a.p u ∧ InjOn u (span a.p) ∧ arc f a = u '' span a.p := by
  obtain ⟨u,t⟩ := uniform (G := graph f a) (C := a.p) h
  have r (s) (hs : s ∈ span a.p) := (sectionEq (f := f) (a := a) _ _).mp (t.2 s hs).1
  refine ⟨u,t,?_,?_⟩
  · intro s hs v hv e
    rw [← (r s hs).2,e,(r v hv).2]
  · ext x
    constructor
    · rintro ⟨hx,hb,hs⟩
      exact ⟨_,hs,((t.2 _ hs).2.2 x hb (sectionEq _ _ |>.mpr ⟨hx,rfl⟩)).symm⟩
    · rintro ⟨s,hs,rfl⟩
      have ht := (t.2 s hs).2.1
      exact ⟨(r s hs).1,mem_closedBall.mpr (by linarith [dist_nonneg (x := u s) (y := center a.p.d)]),
        (r s hs).2.symm ▸ hs⟩

theorem connected (h : good f a = true) : IsConnected (arc f a) := by
  obtain ⟨u,t,_,eq⟩ := traces h
  rw [eq]
  exact (isConnected_Icc (estimates (G := graph f a) (C := a.p) h).2.1.le).image u t.1

theorem seam {c : Chart n} (h : good f c = true)
    (l : inside (wide c.p.d) a = true) (r : inside (wide c.p.d) b = true) :
    (arc f a ∩ arc f b).Nonempty := by
  obtain ⟨x,hx,hb,_⟩ := (connected h).1
  have e := contain l (wide_ok hb)
  have d := contain r (wide_ok hb)
  exact ⟨x,⟨hx,e.1,Ioo_subset_Icc_self e.2⟩,hx,d.1,Ioo_subset_Icc_self d.2⟩

def region (f : Model n) (l : List (Chart n)) := {x | ∃ a ∈ l, x ∈ arc f a}
structure Valid (f : Model n) (l : List (Chart n)) : Prop where
  checks : ∀ a ∈ l, good f a = true
  conn : IsConnected (region f l)

theorem first (h : good f a = true) : Valid f [a] := by
  exact ⟨by simpa using h,by simpa [region] using connected h⟩

theorem step {l} (h : good f a = true) (e : (arc f a ∩ arc f b).Nonempty)
    (t : Valid f (b::l)) : Valid f (a::b::l) := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|h'
    · exact h
    · exact t.checks x h'
  · have eq : region f (a::b::l) = arc f a ∪ region f (b::l) := by
      ext x
      simp only [region,mem_setOf_eq,List.mem_cons,mem_union]
      grind
    rw [eq]
    obtain ⟨x,s,v⟩ := e
    exact IsConnected.union ⟨x,s,b,List.mem_cons_self,v⟩ (connected h) t.conn

def projected (d : Data (size n)) (i : Fin (n+1)) :=
  wide d (if h : i.val < n then left ⟨i.val,h⟩ else Fin.last (n+n))

theorem isolate {l} (t : Valid f l) (ha : a ∈ l) {k : Fin n} {d : Data (size n)}
    (ok : check (augment f k) d = true) (fit : inside (projected (n := n) d) a = true) :
    ∃! z, z ∈ closedBall (center d) (dec d.r) ∧ sys (augment f k) z = 0 ∧
      base n z ∈ region f l ∧ a.phase.real.eval (base n z) ∈ Ioo (dec a.p.lo) (dec a.p.hi) ∧
      TurnAt (border f k) (par n) (base n z) (vel n z) ∧
      ∃ u, Tracks (graph f a) a.p u ∧ u (a.phase.real.eval (base n z)) = base n z := by
  obtain ⟨z,⟨hz,e,tr⟩,_⟩ := certifyFold (matches_auto _ _) ok
  have p (i) : Holds (projected (n := n) d i) (base n z i) := by
    simp only [projected,base,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply]
    exact wide_ok hz _
  obtain ⟨box,hs⟩ := contain fit p
  have r : zeros f (base n z) := fun i => congrFun tr.1 i
  obtain ⟨u,h,_⟩ := traces (t.checks a ha)
  have eq := (h.2 _ (Ioo_subset_Icc_self hs)).2.2 _ box (sectionEq _ _ |>.mpr ⟨r,rfl⟩)
  exact ⟨z,⟨hz,e,⟨a,ha,r,box,Ioo_subset_Icc_self hs⟩,hs,tr,u,h,eq.symm⟩,
    fun y hy => (verify ok).1.unique ⟨hy.1,hy.2.1⟩ ⟨hz,e⟩⟩
end
end LeanCAP.Atlas
