import TOD6_HORIZON_GENERATOR_INFINITE_BRANCH_FINITE_CONTACT_DEADLINE_R2

open Set MeasureTheory
namespace EMClassification

/-- The finite duration picked from the original height equation
    forces the actual oriented screen curve to hit its center. -/
theorem horizon_actual_infinite_branch_hit_before_deadline
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : B) (a C u₀ m : ℝ) (hC : 0 < C) (h₀ : 0 < u₀) (hm : 0 ≤ m) :
    ∃ b > a, ∀ (u du : ℝ → ℝ) (β : ℝ → B), u a = u₀ →
      Continuous u →
      (∀ t ∈ Icc a b, 0 < u t) →
      (∀ t ∈ Icc a b, HasDerivAt u (du t) t) →
      (∀ t ∈ Ioo a b, -C*(u t)^2 ≤ du t) →
      (∀ t ∈ Icc a b, β t = (m - ∫ s in a..t, u s) • e) →
      ∃ t ∈ Icc a b, β t = 0 := by
  obtain ⟨b,hab,hb⟩ := horizon_generator_infinite_branch_finite_contact_deadline a C u₀ m hC h₀ hm
  refine ⟨b,hab,?_⟩
  intro u du β hu hUC hPos hD hEq hβ
  have hUb : m < ∫ s in a..b, u s := hb u du hu hPos hD hEq
  let R := fun t => m - ∫ s in a..t, u s
  have hRc : ContinuousOn R (Icc a b) := by
    apply (continuous_iff_continuousAt.mpr (fun t => ?_)).continuousOn
    have h := intervalIntegral.integral_hasDerivAt_right
      (hUC.intervalIntegrable a t)
      (hUC.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (by simp))
      hUC.continuousAt
    exact (h.const_sub m).continuousAt
  have hRa : R a = m := by simp [R]
  have hRb : R b < 0 := sub_neg.mpr hUb
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab.le hRc
    (show 0 ∈ Icc (R b) (R a) from ⟨hRb.le, by rwa [hRa]⟩)
  exact ⟨t,ht,by rw [hβ t ht]; change R t • e = 0; rw [he,zero_smul]⟩

end EMClassification
#print axioms EMClassification.horizon_actual_infinite_branch_hit_before_deadline