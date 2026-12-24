import TOD6_HORIZON_MOSER_SOBOLEV_POWER_GRADIENT_R3
import TOD6_HORIZON_MOSER_POWER_ENERGY_INTEGRAL

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Integrate the true cutoff gradient and eliminate the same weighted
logarithmic energy, before Sobolev changes p to 3p. -/
theorem horizon_moser_same_power_sobolev_energy
    (μ : Measure E) (η W Z : E → ℝ) (n : ℕ)
    {c C₁ C₂ : ℝ} (hc : 0 < c)
    (hDiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ η x ∧ DifferentiableAt ℝ W x ∧
      0 ≤ η x ∧ 1 ≤ W x ∧ ‖fderiv ℝ W x‖ ≤ Z x)
    (h0 : Integrable (fun x => ‖fderiv ℝ (fun y => η y*W y^n) x‖^2) μ)
    (h1 : Integrable (fun x => W x^(2*n)*‖fderiv ℝ η x‖^2) μ)
    (h2 : Integrable (fun x => W x^(2*n)*η x^2*Z x^2) μ)
    (hEnergy : (c/2)*(∫ x, W x^(2*n)*η x^2*Z x^2 ∂μ) ≤
      C₁*(∫ x, W x^(2*n)*η x^2 ∂μ)+C₂*(∫ x, W x^(2*n)*‖fderiv ℝ η x‖^2 ∂μ)) :
    (∫ x, ‖fderiv ℝ (fun y => η y*W y^n) x‖^2 ∂μ) ≤
      ((4*(n:ℝ)^2/c)*C₁)*(∫ x, W x^(2*n)*η x^2 ∂μ)+
      (2+(4*(n:ℝ)^2/c)*C₂)*(∫ x, W x^(2*n)*‖fderiv ℝ η x‖^2 ∂μ) := by
  have hPt : ∀ᵐ x ∂μ, ‖fderiv ℝ (fun y => η y*W y^n) x‖^2 ≤
      2*(W x^(2*n)*‖fderiv ℝ η x‖^2) + (2*(n:ℝ)^2)*(W x^(2*n)*η x^2*Z x^2) := by
    filter_upwards [hDiff] with x hx
    obtain ⟨hη,hW,hη₀,hW₁,hZ⟩ := hx
    exact (horizon_moser_sobolev_power_gradient_bound hη hW hη₀ hW₁ n hZ).trans_eq (by ring)
  have hI := integral_mono_ae h0 ((h1.const_mul 2).add (h2.const_mul (2*(n:ℝ)^2))) hPt
  simp only [Pi.add_apply] at hI
  rw [integral_add (h1.const_mul 2) (h2.const_mul (2*(n:ℝ)^2)),integral_const_mul,integral_const_mul] at hI
  have hE := mul_le_mul_of_nonneg_left hEnergy (show 0 ≤ 4*(n:ℝ)^2/c by positivity)
  have hC : (4*(n:ℝ)^2/c)*(c/2) = 2*(n:ℝ)^2 := by field_simp; ring
  rw [← mul_assoc,hC,mul_add,← mul_assoc,← mul_assoc] at hE
  linarith only [hI,hE]

end
end EMClassification
#print axioms EMClassification.horizon_moser_same_power_sobolev_energy