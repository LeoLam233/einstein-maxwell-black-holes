import TOD6_HORIZON_GENERATOR_SCREEN_INTEGRAL_CAUCHY
import TOD6_HORIZON_GENERATOR_FINITE_SCREEN_ENERGY

open Set MeasureTheory
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem horizon_generator_finite_time_screen_displacement
    (B V : ℝ → E) (u du : ℝ → ℝ) (a b C c : ℝ)
    (hab : a ≤ b) (hC : 0 ≤ C) (hc : 0 < c)
    (hB : ContinuousOn B (Icc a b))
    (hBV : ∀ t ∈ Ioo a b, HasDerivAt B (V t) t)
    (hV : IntervalIntegrable V volume a b)
    (hV₂ : IntervalIntegrable (fun t => ‖V t‖^2) volume a b)
    (hU : ∀ t ∈ Icc a b, 0 < u t) (hCap : ∀ t ∈ Icc a b, u t ≤ 2*u a)
    (hD : ∀ t ∈ Icc a b, HasDerivAt u (du t) t)
    (hDu : IntervalIntegrable du volume a b)
    (h : ∀ t ∈ Ioo a b, du t ≤ C*(u t)^2-c*‖V t‖^2) :
    ‖B b - B a‖^2 ≤ ((b-a)/c)*(u a+4*C*(u a)^2*(b-a)) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hB hBV hV
  have hBound : ‖B b - B a‖ ≤ ∫ t in a..b,‖V t‖ := by
    rw [← hFTC]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have hL := horizon_generator_scalar_screen_integral_Cauchy (fun t => ‖V t‖) hab hV.norm hV₂
  have hEnergy := horizon_generator_finite_time_screen_energy u du (fun t => ‖V t‖) a b C c
    hab hC hc hU hCap hD hDu hV₂ h
  calc
    _ ≤ (∫ t in a..b,‖V t‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hBound 2
    _ ≤ (b-a)*(∫ t in a..b,‖V t‖^2) := hL
    _ ≤ (b-a)*((u a+4*C*(u a)^2*(b-a))/c) :=
      mul_le_mul_of_nonneg_left hEnergy (sub_nonneg.mpr hab)
    _ = _ := by ring

end
end EMClassification
#print axioms EMClassification.horizon_generator_finite_time_screen_displacement
