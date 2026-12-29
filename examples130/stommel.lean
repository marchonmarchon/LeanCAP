import LeanCAP.Classification
open LeanCAP.Classification Set
namespace GlobalCheck
theorem result :
    ∃ q ∈ Ioo (220641444199607/562949953421312 : ℝ) (27580180524951/70368744177664), peakEq (3/10) q = (3)*(1-(3/10)) ∧
      (∀ r ≥ 0, peakEq (3/10) r = (3)*(1-(3/10)) → r = q) ∧
      flow (3) (3/10) q ∈ Icc (23671192883452825725349608945836738551121469/19400783311090554809550542101021302823321600) (189369543067623336440575951420317702363233949/155206266488724240405998051147326438726696960) ∧
      regimes (states (3) (3/10)) (9/10) (flow (3) (3/10) q) := by
  have h := certified (A := 3) (b := 3/10) (lo := 220641444199607/562949953421312) (hi := 27580180524951/70368744177664)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [peakEq]) (by norm_num [peakEq]) (by norm_num)
  norm_num [height] at h ⊢
  exact h
#print axioms result
end GlobalCheck
