import Triangular
namespace Trusted.Batch
open Trusted.Tri

abbrev Word := List Char
abbrev Cell := Word × Word
abbrev Line := List Cell
abbrev Table := List Line

def flat (r : Line) : List Word := r.flatMap fun x => [x.1,x.2]
def join {α : Type} (sep : α) : List (List α) → List α
  | [] => []
  | [x] => x
  | x :: y :: ys => x ++ sep :: join sep (y :: ys)

def lines (t : Table) := join [';'] (t.map flat)
def render (t : Table) : String :=
  String.ofList (join ' ' (['M'] :: [':'] :: lines t))

private theorem mapJoin {α β : Type} (f : α → β) (s : α) (xs : List (List α)) :
    (join s xs).map f = join (f s) (xs.map (List.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp only [List.map_cons,join.eq_3,List.map_append,ih]

private theorem inJoin {α : Type} (p : α → Prop) (s : α) (xs : List (List α))
    (hp : p s) (h : ∀ r ∈ xs, ∀ x ∈ r, p x) : ∀ x ∈ join s xs, p x := by
  induction xs with
  | nil => simp [join]
  | cons x xs ih =>
    have hx := h x (by simp)
    cases xs with
    | nil => exact hx
    | cons y ys =>
      have hy := ih (fun a ha => h a (by simp [ha]))
      rw [join]
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hx a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hp
      exact hy a ha

def clean (w : Word) := ' ' ∉ w ∧ w ≠ [';']
instance (w : Word) : Decidable (clean w) := by unfold clean; infer_instance

private theorem goAppend {α : Type} [BEq α] [LawfulBEq α] (sep : α)
    (xs tail acc : List α) (h : sep ∉ xs) :
    List.splitOnP.go (· == sep) (xs ++ tail) acc =
      List.splitOnP.go (· == sep) tail (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.cons_append,List.splitOnP.go.eq_2,if_neg (fun e => h.1 (eq_of_beq e).symm)]
    rw [ih _ h.2]
    simp

private theorem splitJoin {α : Type} [BEq α] [LawfulBEq α] (sep : α)
    (xs : List (List α)) (hn : xs ≠ []) (h : ∀ v ∈ xs, sep ∉ v) :
    (join sep xs).splitOn sep = xs := by
  unfold List.splitOn List.splitOnP
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    have ha := h a (by simp)
    cases rest with
    | nil =>
      simpa [join,List.splitOnP.go] using goAppend sep a [] [] ha
    | cons b bs =>
      have step := ih (by simp) (fun x hx => h x (by simp [hx]))
      rw [join,goAppend sep _ _ _ ha]
      simp [List.splitOnP.go,step]

def number (x : Cell) : Option ℚ := do
  let a ← integer x.1
  let b ← natural x.2
  if b = 0 then none else some ((a : ℚ) / b)

theorem read_flat (r : Line) :
    readRow ((flat r).map String.ofList) = r.mapM number := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [flat,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,readRow]
    unfold flat at ih
    rw [ih]
    simp [rational,number,List.mapM_cons]

def safe (r : Line) := ∀ w ∈ flat r, clean w
instance (r : Line) : Decidable (safe r) := by unfold safe; infer_instance

theorem parsed (t : Table) (hn : t ≠ []) (hs : ∀ r ∈ t, safe r) :
    readRows (render t) = t.mapM (fun r => r.mapM number) := by
  have words : ∀ w ∈ lines t, ' ' ∉ w := by
    refine inJoin (fun w => ' ' ∉ w) [';'] (t.map flat) (by simp) ?_
    intro v hv w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    exact (hs r hr w hw).1
  have rows : ∀ r ∈ t, ";" ∉ (flat r).map String.ofList := by
    intro r hr h
    obtain ⟨w,hw,he⟩ := List.mem_map.mp h
    have eq := congrArg String.toList he
    rw [String.toList_ofList] at eq
    exact (hs r hr w hw).2 (eq.trans (by decide +kernel))
  unfold readRows tokens render
  rw [String.toList_ofList,splitJoin _ _ (by simp) (by simp; exact words)]
  simp only [List.map_cons,lines,mapJoin,List.map_map]
  have e1 : String.ofList [';'] = ";" := rfl
  rw [e1]
  have eq := splitJoin ";" (t.map (List.map String.ofList ∘ flat)) (by simpa using hn)
    (by simpa using rows)
  simp only [eq,List.mapM_map]
  have hfun : readRow ∘ List.map String.ofList ∘ flat = fun r => r.mapM number := funext read_flat
  rw [hfun]

structure Plan where
  n : ℕ
  up : Bool
  result : Label
  witness : ℕ

def rule (p : Plan) (i j : ℕ) (v : ℚ) : Bool :=
  if i = j then
    match p.result with
    | .stable => decide (v < 0)
    | .neutral => decide (v ≤ 0 ∧ (i = p.witness → v = 0))
    | .growing => decide (i = p.witness → 0 < v)
  else if (if p.up then j < i else i < j) then decide (v = 0) else true

def rowCheck (p : Plan) (i : ℕ) (r : Line) : Bool :=
  (flat r).all (fun w => decide (clean w)) &&
    match r.mapM number with
    | none => false
    | some q => decide (q.length = p.n) && q.zipIdx.all (fun x => rule p i x.2 x.1)

inductive Checked (p : Plan) : ℕ → Table → Prop
  | nil : Checked p p.n []
  | cons {i r t} (hr : rowCheck p i r = true) (tail : Checked p (i+1) t) :
      Checked p i (r :: t)

def good (p : Plan) (i : ℕ) (q : List ℚ) :=
  q.length = p.n ∧ ∀ j : ℕ, ∀ hj : j < q.length, rule p i j q[j] = true

theorem unpack {p : Plan} {k : ℕ} {t : Table} (h : Checked p k t) :
    k + t.length = p.n ∧ (∀ r ∈ t, safe r) ∧
    ∃ rs, t.mapM (fun r => r.mapM number) = some rs ∧ rs.length = t.length ∧
      ∀ i : ℕ, ∀ hi : i < rs.length, good p (k+i) rs[i] := by
  induction h with
  | nil => exact ⟨by simp,by simp,[],rfl,rfl,by simp⟩
  | @cons i r t hr _ ih =>
    obtain ⟨hlen,hs,rs,he,hlen',hg⟩ := ih
    unfold rowCheck at hr
    obtain ⟨cleanR,hr⟩ := Bool.and_eq_true_iff.mp hr
    have s : safe r := by simpa [safe,List.all_eq_true] using cleanR
    cases eq : r.mapM number with
    | none => simp [eq] at hr
    | some q =>
      simp only [eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hr
      refine ⟨by simp; omega,by simp [s]; exact hs,q :: rs,?_,by simp [hlen'],?_⟩
      · simp [List.mapM_cons,eq,he]
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero,List.getElem_cons_zero]
          refine ⟨hr.1,fun m hm => ?_⟩
          have z := List.forall_mem_iff_getElem.mp hr.2 m (by simpa using hm)
          simpa using z
        | succ j =>
          simp only [List.getElem_cons_succ]
          rw [show i+j.succ = i+1+j by omega]
          exact hg j (by simpa using hj)

theorem sound (p : Plan) (t : Table) (hw : p.witness < p.n)
    (h : Checked p 0 t) : Trusted.Tri.Certified (render t) p.result := by
  obtain ⟨ht,hs,rs,he,hlen,hg⟩ := unpack h
  have size : rs.length = p.n := by omega
  have hn : t ≠ [] := by intro e; simp [e] at ht; omega
  have sq : square rs := by
    refine ⟨by omega,?_⟩
    rw [List.forall_mem_iff_getElem]
    exact fun i hi => (hg i hi).1.trans size.symm
  have all (i j : Fin rs.length) : rule p i.val j.val (entries rs i j) = true := by
    obtain ⟨hj,e⟩ := List.getElem?_eq_some_iff.mp (entry_exact rs sq i j)
    rw [← e]
    simpa using (hg i.val i.isLt).2 j.val hj
  have tri : upper (entries rs) ∨ lower (entries rs) := by
    cases u : p.up
    · right
      intro i j hij
      have lt : i.val < j.val := hij
      simpa [rule,u,lt,lt.ne] using all i j
    · left
      intro i j hij
      have lt : j.val < i.val := hij
      simpa [rule,u,lt,lt.ne'] using all i j
  refine ⟨rs,(parsed t hn hs).trans he,sq,tri,entry_exact rs sq,?_⟩
  let w : Fin rs.length := ⟨p.witness,by omega⟩
  have d (i : Fin rs.length) := all i i
  have eq : label (entries rs) = p.result := by
    cases e : p.result with
    | stable =>
      have neg (i) : entries rs i i < 0 := by simpa [rule,e] using d i
      have no : ¬ ∃ i, 0 < entries rs i i := fun ⟨i,hp⟩ => (neg i).not_ge hp.le
      simp [label,no,neg]
    | growing =>
      have pos : 0 < entries rs w w := by simpa [rule,e,w] using d w
      exact if_pos ⟨w,pos⟩
    | neutral =>
      have z : entries rs w w = 0 := by
        have step := d w
        simp [rule,e,w] at step
        exact step.2
      have le (i) : entries rs i i ≤ 0 := by
        have step := d i
        simp [rule,e] at step
        exact step.1
      have no : ¬ ∃ i, 0 < entries rs i i := fun ⟨i,hp⟩ => (le i).not_gt hp
      have nn : ¬ ∀ i, entries rs i i < 0 := fun a => (a w).ne z
      unfold label
      rw [if_neg no,if_neg nn]
  rw [← eq]
  exact label_sound _ tri

#print axioms parsed
#print axioms unpack
#print axioms sound
end Trusted.Batch
