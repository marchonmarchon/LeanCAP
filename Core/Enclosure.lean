import Rational
namespace Trusted.Enclosure
open RatField Batch
variable {n : ℕ}
structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def con (c : ℚ) : Box := ⟨c,c⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def times (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.hi*b.lo)) (min (a.lo*b.hi) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.hi*b.lo)) (max (a.lo*b.hi) (a.hi*b.hi))⟩
def recip (a : Box) : Box := ⟨a.hi⁻¹,a.lo⁻¹⟩
def avoids (a : Box) := decide (0 < a.lo ∨ a.hi < 0)
def inside (a : Box) (x : ℝ) := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)
variable {a b : Box} {x y : ℝ}
theorem constant (q : ℚ) : inside (con q) q := ⟨le_rfl,le_rfl⟩
theorem sum (hx : inside a x) (hy : inside b y) : inside (plus a b) (x+y) := by
  simpa [inside,plus] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
private theorem span {l u t z : ℝ} (h : l ≤ t ∧ t ≤ u) :
    min (l*z) (u*z) ≤ t*z ∧ t*z ≤ max (l*z) (u*z) := by
  rcases le_total 0 z with hz|hz
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1 hz),
      (mul_le_mul_of_nonneg_right h.2 hz).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.2 hz),
      (mul_le_mul_of_nonpos_right h.1 hz).trans (le_max_left _ _)⟩
theorem product (hx : inside a x) (hy : inside b y) : inside (times a b) (x*y) := by
  have p := span (z := (b.lo : ℝ)) hx
  have q := span (z := (b.hi : ℝ)) hx
  have r := span (z := x) hy
  rw [mul_comm _ x,mul_comm (b.hi : ℝ) x,mul_comm y x] at r
  unfold inside times
  push_cast
  exact ⟨(min_le_min p.1 q.1).trans r.1,r.2.trans (max_le_max p.2 q.2)⟩
theorem separated (_hx : inside a x) (h : avoids a = true) : 0 < (a.lo : ℝ) ∨ (a.hi : ℝ) < 0 := by
  simp [avoids] at h
  exact_mod_cast h
theorem nonzero (hx : inside a x) (h : avoids a = true) : x ≠ 0 := by
  rcases separated hx h with p|p
  · exact (p.trans_le hx.1).ne'
  · exact (hx.2.trans_lt p).ne
private theorem neginv {l u : ℝ} (h : l ≤ u) (h' : u < 0) : u⁻¹ ≤ l⁻¹ := by
  simpa using inv_anti₀ (neg_pos.mpr h') (neg_le_neg h)
theorem inverse (hx : inside a x) (h : avoids a = true) : inside (recip a) x⁻¹ := by
  simp only [inside,recip,Rat.cast_inv]
  rcases separated hx h with p|p
  · exact ⟨inv_anti₀ (p.trans_le hx.1) hx.2,inv_anti₀ p hx.1⟩
  · exact ⟨neginv hx.2 p,neginv hx.1 (hx.2.trans_lt p)⟩

def bound (B : Fin n → Box) : RatField.Expr n → Box
  | .x i => B i
  | .c c => con c
  | .add u v => plus (bound B u) (bound B v)
  | .mul u v => times (bound B u) (bound B v)
  | .inv u => recip (bound B u)
def valid (B : Fin n → Box) : RatField.Expr n → Bool
  | .x _ | .c _ => true
  | .add u v | .mul u v => valid B u && valid B v
  | .inv u => valid B u && avoids (bound B u)

theorem rangeOK (B : Fin n → Box) (e : RatField.Expr n) (h : valid B e = true)
    (v : Space n) (hv : ∀ i, inside (B i) (v i)) :
    Domain v e ∧ inside (bound B e) (eval v e) ∧ ContinuousAt (fun w => eval w e) v := by
  induction e with
  | x i => exact ⟨trivial,hv i,(continuous_apply i).continuousAt⟩
  | c r => exact ⟨trivial,constant r,continuousAt_const⟩
  | add u w hu hw =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨a1,a2,a3⟩ := hu h.1
    obtain ⟨b1,b2,b3⟩ := hw h.2
    exact ⟨⟨a1,b1⟩,sum a2 b2,a3.add b3⟩
  | mul u w hu hw =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨a1,a2,a3⟩ := hu h.1
    obtain ⟨b1,b2,b3⟩ := hw h.2
    exact ⟨⟨a1,b1⟩,product a2 b2,a3.mul b3⟩
  | inv u hu =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨a1,a2,a3⟩ := hu h.1
    have nz := nonzero a2 h.2
    exact ⟨⟨a1,nz⟩,inverse a2 h.2,a3.inv₀ nz⟩

def boxes : List Word → Option (List Box)
  | [] => some []
  | p::q::r::s::t => do
    let l ← Batch.number (p,q)
    let u ← Batch.number (r,s)
    if l ≤ u then return ⟨l,u⟩ :: (← boxes t) else none
  | _ => none
abbrev Query (n : ℕ) := List Box × RatField.Expr n
def readBox (n : ℕ) (ws : List Word) : Option (Query n) := do
  let [['I']::k::ps,body] := ws.splitOn [':'] | none
  let d ← natural k
  let bs ← boxes ps
  let e ← RatField.row n body []
  if d = n ∧ 1 ≤ n ∧ n ≤ 10 ∧ bs.length = n then some (bs,e) else none
def readRaw (n : ℕ) (raw : String) := readBox n (raw.toList.splitOn ' ')
theorem readOK (ws : List Word) (hn : ws ≠ []) (hs : ∀ w ∈ ws, ' ' ∉ w)
    (m : Query n) (hp : readBox n ws = some m) : readRaw n (renderWords ws) = some m := by
  simpa only [readRaw,renderWords,String.toList_ofList,RatField.splitJoin ' ' ws hn hs] using hp
def sides (m : Query n) (i : Fin n) := m.1[i.val]?.getD (con 0)
def Enclosed (n : ℕ) (raw : String) (out : Box) : Prop :=
  ∃ m : Query n, readRaw n raw = some m ∧ m.1.length = n ∧
    (∀ i, (sides m i).lo ≤ (sides m i).hi) ∧
    ∀ v : Space n, (∀ i, inside (sides m i) (v i)) → Domain v m.2 ∧ inside out (eval v m.2)
theorem enclose (raw : String) (m : Query n) (out : Box) (hp : readRaw n raw = some m)
    (hl : m.1.length = n ∧ ∀ i, (sides m i).lo ≤ (sides m i).hi)
    (hv : valid (sides m) m.2 = true) (ho : bound (sides m) m.2 = out) : Enclosed n raw out := by
  subst out
  refine ⟨m,hp,hl.1,hl.2,fun v h => ?_⟩
  obtain ⟨d,r,_⟩ := rangeOK _ _ hv v h
  exact ⟨d,r⟩

def showBox (b : Box) : String :=
  toString b.lo.num ++ " " ++ toString b.lo.den ++ " " ++ toString b.hi.num ++ " " ++ toString b.hi.den
end Trusted.Enclosure
#print axioms Trusted.Enclosure.enclose
