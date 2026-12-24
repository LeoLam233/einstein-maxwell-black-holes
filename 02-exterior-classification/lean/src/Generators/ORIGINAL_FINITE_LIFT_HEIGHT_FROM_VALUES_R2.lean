import TOD6_HORIZON_GENERATOR_TUBE_HEIGHT_INEQUALITIES_R2

namespace EMClassification

/-- Apply the original affine cancellation and the timelike bound to
    the same physical velocity. E,B,Q are the actual written (ss error,
    screen cross, screen quadratic) slots before the change. -/
theorem horizon_original_finite_lift_inequality_from_chart_values
    (P a κ u du E B Q C d amin amax v : ℝ)
    (hP : 0 < P) (hMin : 0 < amin) (ha₀ : amin ≤ a) (ha₁ : a ≤ amax)
    (hC : 0 ≤ C) (hd : 0 < d)
    (hE : |E| ≤ C*(P*u)^2) (hB : |B| ≤ C*(P*u*v))
    (hQ : d*v^2 ≤ Q)
    (hTime : (-2*a*κ*(P*u)+E) * (1/P)^2 +
        2*a*(1/P)*(P*du+κ*u)+2*(1/P)*B+Q < 0) :
    du ≤ ((C+C^2/(d/2))/(2*amin))*u^2 - (d/(4*amax))*v^2 := by
  have hEq := horizon_generator_affine_cross_cancellation P a κ u E 1 du B Q hP.ne'
  simp only [mul_one,one_pow] at hEq
  have hTime' : 2*a*du+E/P^2+2*(B/P)+Q < 0 := hEq ▸ hTime
  have hE' := horizon_generator_affine_remainder_bound P C u E hP.ne' hE
  have hB₀ : |B| ≤ C*(P*(u*v)) := by simpa only [mul_assoc] using hB
  have hB' := horizon_generator_affine_mixed_bound P C (u*v) B hP hB₀
  have hEl : -C*u^2 ≤ E/P^2 := by
    have h := neg_abs_le (E/P^2)
    linarith
  have hBl : -C*u*v ≤ B/P := by
    have h := neg_abs_le (B/P)
    rw [←mul_assoc] at hB'
    linarith
  exact horizon_generator_tube_timelike_height_bound a amin amax C d u du v (E/P^2) (B/P) Q
    hMin ha₀ ha₁ hC hd hEl hBl hQ hTime'

end EMClassification
#print axioms EMClassification.horizon_original_finite_lift_inequality_from_chart_values