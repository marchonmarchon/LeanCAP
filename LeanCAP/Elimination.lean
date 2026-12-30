import LeanCAP.Classification

namespace LeanCAP.Elimination

/-- Project to a scalar coordinate and recover each point without losing or
duplicating solutions. The equivalence must cover the original equations. -/
theorem transfer {α : Type*} (P : α → Prop) (root : ℝ → Prop)
    (project : α → ℝ) (lift : ℝ → α)
    (section_eq : ∀ t, project (lift t) = t)
    (exact_eq : ∀ z, P z ↔ root (project z) ∧ z = lift (project z))
    {a b : ℝ} (lower : ∀ x, x < a → root x → False)
    (upper : ∀ x, b < x → root x → False) :
    {z | P z}.encard = {x | a ≤ x ∧ x ≤ b ∧ root x}.encard := by
  have e : {z | P z} = lift '' {x | a ≤ x ∧ x ≤ b ∧ root x} := by
    ext z
    constructor
    · intro hz
      obtain ⟨h,r⟩ := (exact_eq z).mp hz
      exact ⟨project z,⟨le_of_not_gt (fun l => lower _ l h),
        le_of_not_gt (fun u => upper _ u h),h⟩,r.symm⟩
    · rintro ⟨x,⟨_,_,h⟩,rfl⟩
      apply (exact_eq _).mpr
      rw [section_eq]
      exact ⟨h,rfl⟩
  have inj : Function.Injective lift :=
    Function.LeftInverse.injective (g := project) section_eq
  rw [e, inj.encard_image]

/-- Identities certifying a polynomial consequence of two equations. -/
theorem consequence {a b c u v : ℝ} (eq : c = u*a + v*b)
    (ha : a = 0) (hb : b = 0) : c = 0 := by
  rw [eq,ha,hb,mul_zero,mul_zero,add_zero]

/-- The test on the scalar root is required to agree with membership of
the reconstructed pair in the requested region. -/
theorem restricted {α : Type*} (P region : α → Prop) (root selected : ℝ → Prop)
    (project : α → ℝ) (lift : ℝ → α)
    (section_eq : ∀ t, project (lift t) = t)
    (exact_eq : ∀ z, P z ↔ root (project z) ∧ z = lift (project z))
    (test : ∀ t, selected t ↔ root t ∧ region (lift t))
    {a b : ℝ} (lower : ∀ x, x < a → root x → False)
    (upper : ∀ x, b < x → root x → False) :
    {z | P z ∧ region z}.encard = {x | a ≤ x ∧ x ≤ b ∧ selected x}.encard := by
  refine transfer (fun z => P z ∧ region z) selected project lift section_eq ?_
    (fun x l e => lower x l ((test x).mp e).1) (fun x l e => upper x l ((test x).mp e).1)
  intro z
  change P z ∧ region z ↔ _
  rw [exact_eq, test]
  constructor
  · rintro ⟨⟨h,e⟩,hz⟩
    exact ⟨⟨h,e ▸ hz⟩, e⟩
  · rintro ⟨⟨h,hz⟩,e⟩
    exact ⟨⟨h,e⟩,e.symm ▸ hz⟩

end LeanCAP.Elimination
