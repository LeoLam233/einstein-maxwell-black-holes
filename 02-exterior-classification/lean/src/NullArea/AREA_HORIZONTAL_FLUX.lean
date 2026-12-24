import NULL_AREA_AC_TRUNCATED_R2

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification

/-- Leibniz's line identity yields the signed horizontal graph flux.
The derivative of the compactly supported primitive integrates to
zero, leaving minus the slope times the weighted boundary value. -/
theorem nullFlux_horizontal_line {l r : ℝ} (hl : l ≤ r) {K : NNReal}
    {F B J : ℝ → ℝ}
    (hF : LipschitzOnWith K F (uIcc l r)) (hlo : F l = 0) (hhi : F r = 0)
    (hB : IntegrableOn B (Ioc l r)) (hJ : IntegrableOn J (Ioc l r))
    (hd : ∀ᵐ x ∂volume.restrict (Ioc l r), deriv F x = B x + J x) :
    (∫ x in Ioc l r, J x) = -(∫ x in Ioc l r, B x) := by
  have hline := AreaRecurrence.flux_line_derivative_zero hF hlo hhi
  rw [intervalIntegral.integral_of_le hl] at hline
  have hsum : (∫ x in Ioc l r, (B x+J x)) = 0 :=
    (integral_congr_ae hd).symm.trans hline
  rw [integral_add hB hJ] at hsum
  linarith only [hsum]

end EMClassification

#print axioms EMClassification.nullFlux_horizontal_line
