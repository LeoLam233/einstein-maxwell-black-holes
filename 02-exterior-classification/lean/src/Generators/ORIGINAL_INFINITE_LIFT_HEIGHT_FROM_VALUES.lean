import TOD6_HORIZON_GENERATOR_TUBE_HEIGHT_INEQUALITIES_R2

namespace EMClassification

/-- Height derivative on the same lifted spacelike cut when the
    horizontal velocity is exactly -u e, ‖e‖=1. The metric quadratic
    remainder is bounded above by one u² constant, independently of ω. -/
theorem horizon_original_infinite_lift_height_from_chart_values
    (P a κ u ω E B Q C d amin : ℝ)
    (hP : 0 < P) (hMin : 0 < amin) (ha : amin ≤ a)
    (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hE : |E| ≤ C*(P*u)^2) (hB : |B| ≤ C*(P*u*u))
    (hQ : Q ≤ d*u^2)
    (hSpace : 0 < (-2*a*κ*(P*u)+E) * (1/P)^2 +
        2*a*(1/P)*(P*ω+κ*u)+2*(1/P)*B+Q) :
    -((3*C+d)/(2*amin))*u^2 ≤ ω := by
  have hEq := horizon_generator_affine_cross_cancellation P a κ u E 1 ω B Q hP.ne'
  simp only [mul_one,one_pow] at hEq
  have hSpace' : 0 < 2*a*ω+E/P^2+2*(B/P)+Q := by
    rw [← hEq]
    exact hSpace
  have hE' := (le_abs_self (E/P^2)).trans
    (horizon_generator_affine_remainder_bound P C u E hP.ne' hE)
  have hB₀ : |B| ≤ C*(P*(u*u)) := by simpa only [mul_assoc] using hB
  have hB' := (le_abs_self (B/P)).trans
    (horizon_generator_affine_mixed_bound P C (u*u) B hP hB₀)
  have hA : E/P^2+2*(B/P)+Q ≤ (3*C+d)*u^2 := by
    rw [← pow_two] at hB'
    nlinarith only [hE',hB',hQ]
  exact horizon_generator_tube_spacelike_slice_height_bound a amin (3*C+d) u ω
    (E/P^2+2*(B/P)+Q) hMin ha (by positivity) hA (by linarith only [hSpace'])

end EMClassification
#print axioms EMClassification.horizon_original_infinite_lift_height_from_chart_values