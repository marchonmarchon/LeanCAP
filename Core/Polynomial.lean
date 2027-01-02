import Neutral
namespace Trusted.Poly
variable {n : ℕ}
inductive Expr (n : ℕ) where
  | x (i : Fin n)
  | c (r : ℚ)
  | add (a b : Expr n)
  | mul (a b : Expr n)
  deriving DecidableEq

open Trusted.Batch
def row (n : ℕ) : List Word → List (Expr n) → Option (Expr n)
  | [], [e] => some e
  | ['x'] :: j :: ts, st => do
    let i ← natural j
    if h : 0 < i ∧ i ≤ n then
      row n ts (.x ⟨i-1, by omega⟩ :: st)
    else none
  | ['c'] :: p :: q :: ts, st => do
    let a ← Batch.number (p,q)
    row n ts (.c a :: st)
  | ['+'] :: ts, b :: a :: st => row n ts (.add a b :: st)
  | ['*'] :: ts, b :: a :: st => row n ts (.mul a b :: st)
  | _, _ => none

abbrev Model (n : ℕ) := List ℚ × List (Expr n)
def coords : List Word → Option (List ℚ)
  | [] => some []
  | p::q::t => do return (← Batch.number (p,q)) :: (← coords t)
  | _ => none

def parseWords (n : ℕ) (ws : List Word) : Option (Model n) := do
  let [['P']::k::ps,body] := ws.splitOn [':'] | none
  let d ← natural k
  let p ← coords ps
  let fs ← (body.splitOn [';']).mapM fun r => row n r []
  if d = n ∧ 3 ≤ n ∧ n ≤ 10 ∧ p.length = n ∧ fs.length = n then some (p,fs) else none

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

def renderWords (ws : List Word) := String.ofList (Batch.join ' ' ws)
def parse (n : ℕ) (raw : String) := parseWords n (raw.toList.splitOn ' ')
theorem parsed (ws : List Word) (hn : ws ≠ []) (hs : ∀ w ∈ ws, ' ' ∉ w)
    (m : Model n) (hp : parseWords n ws = some m) : parse n (renderWords ws) = some m := by
  simpa only [parse,renderWords,String.toList_ofList,splitJoin ' ' ws hn hs] using hp

def pt (m : Model n) (i : Fin n) := m.1[i.val]?.getD 0
def eqn (m : Model n) (i : Fin n) := m.2[i.val]?.getD (.c 0)
def val (p : Fin n → ℚ) : Expr n → ℚ
  | .x i => p i
  | .c r => r
  | .add a b => val p a + val p b
  | .mul a b => val p a * val p b
def partialQ (p : Fin n → ℚ) (j : Fin n) : Expr n → ℚ
  | .x i => if i = j then 1 else 0
  | .c _ => 0
  | .add a b => partialQ p j a + partialQ p j b
  | .mul a b => val p a * partialQ p j b + val p b * partialQ p j a

def matchesJ (m : Model n) (J : Tri.Mat n) :=
  ∀ i, val (pt m) (eqn m i) = 0 ∧ ∀ j, partialQ (pt m) j (eqn m i) = J i j
instance (m : Model n) (J : Tri.Mat n) : Decidable (matchesJ m J) := by
  unfold matchesJ
  infer_instance

noncomputable section
abbrev Space (n : ℕ) := Fin n → ℝ
def eval (v : Space n) : Expr n → ℝ
  | .x i => v i
  | .c r => r
  | .add a b => eval v a + eval v b
  | .mul a b => eval v a * eval v b
def point (p : Fin n → ℚ) : Space n := fun i => (p i : ℝ)
theorem exact_val (p : Fin n → ℚ) (e : Expr n) : eval (point p) e = (val p e : ℝ) := by
  induction e <;> simp_all [eval,val,point]

def deriv (p : Fin n → ℚ) : Expr n → Space n →L[ℝ] ℝ
  | .x i => ContinuousLinearMap.proj i
  | .c _ => 0
  | .add a b => deriv p a + deriv p b
  | .mul a b => (val p a : ℝ) • deriv p b + (val p b : ℝ) • deriv p a

theorem derivative (p : Fin n → ℚ) (e : Expr n) :
    HasFDerivAt (fun x => eval x e) (deriv p e) (point p) := by
  induction e with
  | x i => exact (deriv p (.x i)).hasFDerivAt
  | c r => exact hasFDerivAt_const _ _
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb =>
    have h := ha.mul hb
    simp only [exact_val] at h
    exact h

theorem action (p : Fin n → ℚ) (e : Expr n) (v : Space n) :
    deriv p e v = ∑ j, (partialQ p j e : ℝ) * v j := by
  induction e with
  | x i => simp [partialQ,deriv,apply_ite ((↑) : ℚ → ℝ),ite_mul]
  | c r => simp [partialQ,deriv]
  | add a b ha hb => simp [deriv,partialQ,add_mul,Finset.sum_add_distrib,ha,hb]
  | mul a b ha hb =>
    simp [deriv,partialQ,add_mul,Finset.sum_add_distrib,ha,hb,
      smul_eq_mul,Finset.mul_sum,mul_assoc]

def field (m : Model n) (v : Space n) : Space n := fun i => eval v (eqn m i)
def Certified (raw : String) (l : Label) (J : Tri.Mat n) : Prop :=
  ∃ m : Model n, parse n raw = some m ∧ m.1.length = n ∧ m.2.length = n ∧
    field m (point (pt m)) = 0 ∧
    (∃ D : Space n →L[ℝ] Space n, HasFDerivAt (field m) D (point (pt m)) ∧
      ∀ v i, D v i = ∑ j, (J i j : ℝ) * v j) ∧
    Means (Tri.characteristic J) l

theorem sound (raw : String) (l : Label) (J : Tri.Mat n) (m : Model n)
    (hp : parse n raw = some m) (hs : m.1.length = n ∧ m.2.length = n)
    (hm : matchesJ m J) (he : Means (Tri.characteristic J) l) :
    Certified raw l J := by
  refine ⟨m,hp,hs.1,hs.2,?_,⟨ContinuousLinearMap.pi (fun i => deriv (pt m) (eqn m i)),?_,?_⟩,he⟩
  · funext i
    simp [field,exact_val,(hm i).1]
  · exact hasFDerivAt_pi.mpr (fun i => derivative _ _)
  · intro v i
    simp only [ContinuousLinearMap.pi_apply,action,(hm i).2]
end
end Trusted.Poly
#print axioms Trusted.Poly.sound
