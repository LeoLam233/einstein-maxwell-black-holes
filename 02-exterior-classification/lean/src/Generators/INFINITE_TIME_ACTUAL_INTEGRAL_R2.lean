import TOD6_HORIZON_GENERATOR_INFINITE_TIME_LOG_DIVERGENCE_R2

open Set MeasureTheory
namespace EMClassification
noncomputable section

theorem horizon_generator_infinite_time_actual_integral_exceeds
    (u du : ℝ → ℝ) (a C M : ℝ) (hC : 0 < C) (hM : 0 ≤ M)
    (hU : ∀ t ≥ a, 0 < u t)
    (hD : ∀ t ≥ a, HasDerivAt u (du t) t)
    (h : ∀ t > a, -C*(u t)^2 ≤ du t) :
    ∃ b ≥ a, M < ∫ t in a..b, u t := by
  obtain ⟨b,hab,hb⟩ := horizon_generator_infinite_time_integral_exceeds a C (u a) M hC
    (hU a le_rfl) hM
  refine ⟨b,hab,hb.trans_le ?_⟩
  have hUC (t : ℝ) (ht : t ∈ Icc a b) : 0 < u t := hU t ht.1
  have hDC (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt u (du t) t := hD t ht.1
  have hCont : ContinuousOn u (Icc a b) := fun t ht => (hDC t ht).continuousAt.continuousWithinAt
  let d := fun t : ℝ => 1+C*u a*(t-a)
  have hDPos (t : ℝ) (ht : t ∈ Icc a b) : 0 < d t := by
    change 0 < 1+C*u a*(t-a)
    have ha := hU a le_rfl
    have ht₁ := sub_nonneg.mpr ht.1
    positivity
  have hContD : Continuous d := continuous_const.add
    (continuous_const.mul (continuous_id.sub continuous_const))
  have hLo : ContinuousOn (fun t => u a/d t) (Icc a b) := continuousOn_const.div hContD.continuousOn (fun t ht => (hDPos t ht).ne')
  apply intervalIntegral.integral_mono_on hab (hLo.intervalIntegrable_of_Icc hab)
    (hCont.intervalIntegrable_of_Icc hab)
  intro t ht
  exact horizon_generator_infinite_time_height_floor u du a t C ht.1 hC.le
    (fun s hs => hU s hs.1) (fun s hs => hD s hs.1) (fun s hs => h s hs.1)

end
end EMClassification
#print axioms EMClassification.horizon_generator_infinite_time_actual_integral_exceeds
