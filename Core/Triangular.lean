import Trusted
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
namespace Trusted.Tri
open Equiv

abbrev Mat (n : ℕ) := Fin n → Fin n → ℚ
variable {n : ℕ}

def upper (A : Mat n) := ∀ i j, j < i → A i j = 0
def lower (A : Mat n) := ∀ i j, i < j → A i j = 0

instance (A : Mat n) : Decidable (upper A) := by unfold upper; infer_instance
instance (A : Mat n) : Decidable (lower A) := by unfold lower; infer_instance

noncomputable def pencil (A : Mat n) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (if i = j then z else 0) - (A i j : ℂ)

noncomputable def characteristic (A : Mat n) (z : ℂ) := (pencil A z).det

private theorem moved (σ : Perm (Fin n)) (hne : σ ≠ 1) :
    (∃ i, i < σ i) ∧ (∃ i, σ i < i) := by
  have diff : ∃ i, σ i ≠ i := by
    by_contra! h
    exact hne (Equiv.ext h)
  obtain ⟨j,hj⟩ := diff
  have eq := Equiv.sum_comp σ (fun i : Fin n => i.val)
  constructor
  · by_contra! h
    exact (ne_of_lt (Finset.sum_lt_sum (s := Finset.univ)
      (f := fun i => (σ i).val) (g := fun i => i.val)
      (fun i _ => (h i)) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (h j) (fun e => hj (Fin.ext e))⟩)) eq
  · by_contra! h
    exact (ne_of_lt (Finset.sum_lt_sum (s := Finset.univ)
      (f := fun i => i.val) (g := fun i => (σ i).val)
      (fun i _ => (h i)) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (h j) (fun e => hj (Fin.ext e.symm))⟩)) eq.symm

theorem factor (A : Mat n) (ht : upper A ∨ lower A) (z : ℂ) :
    characteristic A z = ∏ i, (z - (A i i : ℂ)) := by
  unfold characteristic
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Perm (Fin n))]
  · simp [pencil]
  · intro σ _ hne
    obtain ⟨hup,hlo⟩ := moved σ hne
    have zero : ∃ i, pencil A z (σ i) i = 0 := by
      rcases ht with h|h
      · obtain ⟨i,hi⟩ := hup
        exact ⟨i,by simp [pencil,ne_of_gt hi,h _ _ hi]⟩
      · obtain ⟨i,hi⟩ := hlo
        exact ⟨i,by simp [pencil,ne_of_lt hi,h _ _ hi]⟩
    obtain ⟨i,hi⟩ := zero
    rw [Finset.prod_eq_zero (f := fun j => pencil A z (σ j) j) (Finset.mem_univ i) hi,smul_zero]
  · simp

theorem roots (A : Mat n) (ht : upper A ∨ lower A) (z : ℂ) :
    characteristic A z = 0 ↔ ∃ i, z = (A i i : ℂ) := by
  rw [factor A ht, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

def label (A : Mat n) : Label :=
  if ∃ i, 0 < A i i then .growing else
  if ∀ i, A i i < 0 then .stable else .neutral

theorem label_sound (A : Mat n) (ht : upper A ∨ lower A) :
    Means (characteristic A) (label A) := by
  unfold label
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    exact ⟨_,(roots A ht _).mpr ⟨i,rfl⟩, by simpa using hi⟩
  · rename_i hn
    push Not at hn
    split
    · rename_i h
      intro z hz
      obtain ⟨i,rfl⟩ := (roots A ht z).mp hz
      simpa using h i
    · rename_i h
      push Not at h
      obtain ⟨i,hi⟩ := h
      refine ⟨?_,_,(roots A ht _).mpr ⟨i,rfl⟩,by simp [le_antisymm (hn i) hi]⟩
      intro z hz
      obtain ⟨j,rfl⟩ := (roots A ht z).mp hz
      simpa using hn j

abbrev Rows := List (List ℚ)

def readRow : List String → Option (List ℚ)
  | [] => some []
  | a :: b :: rest => do return (← rational a b) :: (← readRow rest)
  | _ => none

def readRows (raw : String) : Option Rows :=
  match tokens raw with
  | "M" :: ":" :: ts => (ts.splitOn ";").mapM readRow
  | _ => none

def square (rs : Rows) := rs.length > 0 ∧ ∀ row ∈ rs, row.length = rs.length
instance (rs : Rows) : Decidable (square rs) := by unfold square; infer_instance

def entries (rs : Rows) : Mat rs.length :=
  fun i j => (rs[i.val][j.val]?).getD 0

theorem entry_exact (rs : Rows) (hs : square rs) (i j : Fin rs.length) :
    rs[i.val][j.val]? = some (entries rs i j) := by
  have h : j.val < rs[i.val].length := by
    rw [hs.2 _ (List.getElem_mem i.isLt)]
    exact j.isLt
  simp [entries,List.getElem?_eq_getElem h]

def check (raw : String) : Option Label := do
  let rs ← readRows raw
  if square rs ∧ (upper (entries rs) ∨ lower (entries rs)) then
    return label (entries rs)
  else none

def Certified (raw : String) (l : Label) : Prop :=
  ∃ rs, readRows raw = some rs ∧ square rs ∧
    (upper (entries rs) ∨ lower (entries rs)) ∧
    (∀ i j : Fin rs.length, rs[i.val][j.val]? = some (entries rs i j)) ∧
    Means (characteristic (entries rs)) l

theorem sound (raw : String) (l : Label) (h : check raw = some l) :
    Certified raw l := by
  unfold check at h
  cases e : readRows raw with
  | none => simp [e] at h
  | some rs =>
    by_cases valid : square rs ∧ (upper (entries rs) ∨ lower (entries rs))
    · have hl : label (entries rs) = l := by simpa [e,valid] using h
      subst l
      exact ⟨rs,e,valid.1,valid.2,entry_exact rs valid.1,label_sound _ valid.2⟩
    · simp [e,valid] at h

theorem unique_label {raw : String} {a b : Label}
    (ha : Certified raw a) (hb : Certified raw b) : a = b := by
  obtain ⟨m,hm,_,_,_,pa⟩ := ha
  obtain ⟨n,hn,_,_,_,pb⟩ := hb
  have he : m = n := Option.some.inj (hm.symm.trans hn)
  subst n
  cases a <;> cases b <;> first
    | rfl
    | exact (stable_excludes_growth pa pb).elim
    | exact (stable_excludes_growth pb pa).elim
    | exact (stable_excludes_neutral pa pb).elim
    | exact (stable_excludes_neutral pb pa).elim
    | exact (neutral_excludes_growth pa pb).elim
    | exact (neutral_excludes_growth pb pa).elim

#print axioms factor
#print axioms roots
#print axioms entry_exact
#print axioms label_sound
#print axioms sound
#print axioms unique_label
end Trusted.Tri
