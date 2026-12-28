import LeanCAP.Implicit
namespace LeanCAP.Implicit
open Set

/-- A positive trial step eventually fits the strict residual budget. -/
theorem halve {H q r : ℝ} (hp : 0 < H) (sm : q < 1) (rp : 0 < r) :
    ∃ n : ℕ, H*(1/2:ℝ)^n < (1-q)*r ∧
      ∀ i < n, (1-q)*r ≤ H*(1/2:ℝ)^i := by
  classical
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos (sub_pos.mpr sm) rp) hp)
    (by norm_num : (1/2:ℝ) < 1)
  have ex : ∃ n : ℕ, H*(1/2:ℝ)^n < (1-q)*r :=
    ⟨n,by rw [mul_comm]; exact (lt_div_iff₀ hp).mp hn⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun i hi => le_of_not_gt (Nat.find_min ex hi)⟩

theorem adaptiveStep {f : ℝ → ℝ} {m r q H : ℝ}
    (nz : m ≠ 0) (rp : 0 < r) (hp : 0 < H) (nn : 0 ≤ q) (sm : q < 1)
    (diff : ∀ x ∈ Icc (1-r) (1+r), DifferentiableAt ℝ (g f m) x)
    (bound : ∀ x ∈ Icc (1-r) (1+r), ‖deriv (g f m) x‖ ≤ q/2)
    (mono : StrictMonoOn f (Icc (1-r) (1+r))) :
    ∃ n : ℕ, (∀ i < n, (1-q)*r ≤ H*(1/2:ℝ)^i) ∧
      Trace f r (H*(1/2:ℝ)^n) (H*(1/2:ℝ)^n) := by
  obtain ⟨n,fit,prev⟩ := halve hp sm rp
  have C : Check f m r (H*(1/2:ℝ)^n) q :=
    ⟨nz,rp,by positivity,nn,sm,fit,diff,bound⟩
  exact ⟨n,prev,C.run C mono⟩
end LeanCAP.Implicit
