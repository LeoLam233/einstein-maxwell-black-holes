import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_CLOCK_R2

open Set MeasureTheory
namespace EMClassification
noncomputable section

theorem horizon_generator_finite_clock_factor_uniform
    (κ : ℝ → ℝ) (hκ : Continuous κ) (s K T : ℝ) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hBound : ∀ t ∈ Icc 0 s, κ t ≤ K)
    (hT : horizonGeneratorAffineClock κ s ≤ T) :
    horizonGeneratorAffineFactor κ s ≤ 1+K*T := by
  let P := horizonGeneratorAffineFactor κ
  have hP : Continuous P :=
    continuous_iff_continuousAt.mpr fun t =>
      (horizon_generator_affine_factor_derivative κ hκ t).continuousAt
  have hI : IntervalIntegrable (fun t => κ t * P t) volume 0 s := (hκ.mul hP).intervalIntegrable 0 s
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hP.continuousOn
    (fun t _ => horizon_generator_affine_factor_derivative κ hκ t) hI
  have hM := intervalIntegral.integral_mono_on hs hI ((hP.const_mul K).intervalIntegrable (μ:=volume) 0 s)
    (fun t ht => mul_le_mul_of_nonneg_right (hBound t ht) (horizon_generator_affine_factor_positive κ t).le)
  rw [hEq,intervalIntegral.integral_const_mul] at hM
  have h0 : P 0 = 1 := by simp [P,horizonGeneratorAffineFactor]
  rw [h0] at hM
  change P s-1 ≤ K*horizonGeneratorAffineClock κ s at hM
  have hMK := mul_le_mul_of_nonneg_left hT hK
  linarith only [hM,hMK]

end
end EMClassification
#print axioms EMClassification.horizon_generator_finite_clock_factor_uniform
