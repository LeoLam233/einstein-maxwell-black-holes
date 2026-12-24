import TOD6_HORIZON_MOSER_POWER_ENERGY_INTEGRAL

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- Integrated actual logarithmic test, with source/drift absorbed
only after the full weak form has been tested. -/
theorem horizon_moser_power_energy_of_weak_coercive
    (μ : Measure X) {c M J t C : ℝ} (hc : 0 < c) (hJ : 0 ≤ J)
    (A η Z D Q B : X → ℝ)
    (hA : ∀ᵐ x ∂μ, 0 ≤ A x)
    (hZ : Integrable (fun x => A x*η x^2*Z x^2) μ)
    (hη : Integrable (fun x => A x*η x^2) μ)
    (hD : Integrable (fun x => A x*D x^2) μ)
    (hQ : Integrable Q μ)
    (hB : Integrable (fun x => A x*η x^2*B x) μ)
    (hCoer : ∀ᵐ x ∂μ, c*Z x^2-C ≤ B x)
    (hWeak : 0 ≤ ∫ x, Q x-A x*η x^2*B x ∂μ)
    (hFlux : ∀ᵐ x ∂μ, Q x ≤ A x*(2*M*η x*Z x*D x+2*J*η x*D x+t*J*η x^2*Z x)) :
    (c/2)*(∫ x, A x*η x^2*Z x^2 ∂μ) ≤
       (C+J+(t*J)^2/c)*(∫ x, A x*η x^2 ∂μ) + (4*M^2/c+J)*(∫ x, A x*D x^2 ∂μ) := by
  have hPt : ∀ᵐ x ∂μ, c*(A x*η x^2*Z x^2)-C*(A x*η x^2) ≤ A x*η x^2*B x := by
    filter_upwards [hA,hCoer] with x hAx hcX
    exact (by nlinarith only [mul_le_mul_of_nonneg_left hcX (mul_nonneg hAx (sq_nonneg (η x)))])
  have hI := integral_mono_ae ((hZ.const_mul c).sub (hη.const_mul C)) hB hPt
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (hZ.const_mul c) (hη.const_mul C),integral_const_mul,integral_const_mul] at hI
  rw [integral_sub hQ hB] at hWeak
  exact horizon_moser_power_energy_integral μ hc hJ A η Z D Q hA hZ hη hD hQ
    (by linarith only [hI,hWeak]) hFlux

end
end EMClassification
#print axioms EMClassification.horizon_moser_power_energy_of_weak_coercive