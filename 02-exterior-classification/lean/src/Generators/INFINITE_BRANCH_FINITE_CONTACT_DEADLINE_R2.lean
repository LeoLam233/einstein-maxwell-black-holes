import TOD6_HORIZON_GENERATOR_INFINITE_TIME_ACTUAL_INTEGRAL_R2

open Set MeasureTheory
namespace EMClassification
noncomputable section

/-- Choose the finite contact deadline before solving the lifted ODE.
    The lower bound applies to every solution existing up to this time. -/
theorem horizon_generator_infinite_branch_finite_contact_deadline
    (a C u₀ m : ℝ) (hC : 0 < C) (h₀ : 0 < u₀) (hm : 0 ≤ m) :
    ∃ b > a, ∀ (u du : ℝ → ℝ), u a = u₀ →
      (∀ t ∈ Icc a b, 0 < u t) →
      (∀ t ∈ Icc a b, HasDerivAt u (du t) t) →
      (∀ t ∈ Ioo a b, -C * (u t)^2 ≤ du t) →
      m < ∫ t in a..b, u t := by
  obtain ⟨b,hab,hb⟩ :=
    horizon_generator_infinite_time_integral_exceeds a C u₀ m hC h₀ hm
  have hab' : a < b := by
    refine lt_of_le_of_ne hab ?_
    intro he
    subst b
    simp [not_lt.mpr hm] at hb
  refine ⟨b,hab',?_⟩
  intro u du hu₀ hU hD hdu
  let d := fun t : ℝ => 1+C*u₀*(t-a)
  have hP (t : ℝ) (ht : t ∈ Icc a b) : 0 < d t := by
    have hn := sub_nonneg.mpr ht.1
    dsimp [d]
    positivity
  have hLo : ContinuousOn (fun t => u₀/d t) (Icc a b) :=
    continuousOn_const.div
      (continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousOn (fun t ht => (hP t ht).ne')
  have hUcont : ContinuousOn u (Icc a b) := fun t ht =>
    (hD t ht).continuousAt.continuousWithinAt
  apply hb.trans_le
  apply intervalIntegral.integral_mono_on hab
    (hLo.intervalIntegrable_of_Icc hab) (hUcont.intervalIntegrable_of_Icc hab)
  intro t ht
  have hLower := horizon_generator_infinite_time_height_floor u du a t C ht.1 hC.le
    (fun s hs => hU s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs => hD s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs => hdu s ⟨hs.1, hs.2.trans_le ht.2⟩)
  simpa only [d,hu₀] using hLower

end
end EMClassification
#print axioms EMClassification.horizon_generator_infinite_branch_finite_contact_deadline