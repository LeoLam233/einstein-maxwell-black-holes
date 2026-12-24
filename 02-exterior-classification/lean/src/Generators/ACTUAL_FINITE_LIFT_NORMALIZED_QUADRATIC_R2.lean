import TOD6_HORIZON_GENERATOR_ACTUAL_LIFT_WRITTEN_QUADRATIC
import TOD6_HORIZON_GENERATOR_ACTUAL_LIFT_LONGITUDINAL_VELOCITY_POSITIVE
import TOD6_HORIZON_GENERATOR_ORIGINAL_FINITE_LIFT_HEIGHT_FROM_VALUES_R2

namespace EMClassification
noncomputable section

/-- The exact same timelike velocity supplies the affine normalized
quadratic. Positivity of the reciprocal time factor follows from the
physical past null radial vector, not from a separate time assumption. -/
theorem horizon_actual_finite_lift_normalized_quadratic
    {G : Cov2} {O : Set SpaceTimeModel} {T : SpaceTimeModel → SpaceTimeModel}
    (C : ChartCone G O T) {x : SpaceTimeModel} (hx : x ∈ O)
    (N U B : SpaceTimeModel) (s' r' a P κ u E : ℝ)
    (hP : 0 < P) (ha : 0 < a)
    (hSym : ∀ v w, chartB G x v w = chartB G x w v)
    (hN : chartB G x N N = 0) (hNU : chartB G x N U = a)
    (hNB : chartB G x N B = 0)
    (hPast : 0 < chartB G x N (T x))
    (hss : chartB G x U U = -2*a*κ*(P*u)+E)
    (hFuture : ChartTimelike G T x (s' • U+B+r' • N)) :
    let ζ := (P*s')⁻¹
    let du := (r'*ζ-κ*u)/P
    let W := ζ • B
    0 < s' ∧
      (-2*a*κ*(P*u)+E) * (1/P)^2 + 2*a*(1/P)*(P*du+κ*u) +
        2*(1/P)*chartB G x U W + chartB G x W W < 0 := by
  dsimp only
  have hs := horizon_actual_lift_longitudinal_velocity_positive C hx N U B s' r' a
    hN hNU hNB ha hPast hFuture
  let ζ := (P*s')⁻¹
  let du := (r'*ζ-κ*u)/P
  let W := ζ • B
  have hζ : 0 < ζ := inv_pos.mpr (mul_pos hP hs)
  have hS : ζ*s' = 1/P := by
    dsimp [ζ]
    field_simp [hP.ne',hs.ne']
  have hR : ζ*r' = P*du+κ*u := by
    dsimp [du]
    field_simp [hP.ne'] ; ring
  have he : ζ • (s' • U+B+r' • N) = (1/P) • U+W+(P*du+κ*u) • N := by
    rw [smul_add,smul_add,smul_smul,smul_smul,hS,hR]
  have hQ : chartB G x (ζ • (s' • U+B+r' • N)) (ζ • (s' • U+B+r' • N)) < 0 := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hζ (mul_neg_of_pos_of_neg hζ hFuture.1)
  have hNB' : chartB G x N W = 0 := by simp only [W,map_smul,hNB,smul_zero]
  rw [he,horizon_actual_lift_written_quadratic G x N U W (1/P) (P*du+κ*u) hSym hN hNB',
    hss,hNU] at hQ
  exact ⟨hs,by convert hQ using 1 ; ring⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_finite_lift_normalized_quadratic
