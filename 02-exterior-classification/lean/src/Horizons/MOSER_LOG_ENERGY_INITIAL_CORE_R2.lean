import TOD6_HORIZON_MOSER_POWER_TERM_RESTRICT

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- A single exact logarithmic energy bound pays the true derivative
on the initial cube; the bound depends on the cutoff and coefficients,
not on the logarithmic regularization. -/
theorem horizon_moser_log_energy_to_initial_core
    (μ : Measure SpaceModel) [IsFiniteMeasure μ] {K : Set SpaceModel}
    (hK : MeasurableSet K) (η z : SpaceModel → ℝ)
    {c C₁ C₂ D : ℝ} (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hη : ∀ᵐ x ∂μ, 0 ≤ η x ∧ η x ≤ 1)
    (hOne : ∀ x ∈ K, η x = 1)
    (hD : ∀ᵐ x ∂μ, ‖fderiv ℝ η x‖ ≤ D)
    (hZ : Integrable (fun x => η x^2*‖fderiv ℝ z x‖^2) μ)
    (hCut : Integrable (fun x => η x^2) μ)
    (hGrad : Integrable (fun x => ‖fderiv ℝ η x‖^2) μ)
    (hEnergy : (c/2)*(∫ x, η x^2*‖fderiv ℝ z x‖^2 ∂μ) ≤
      C₁*(∫ x, η x^2 ∂μ)+C₂*(∫ x, ‖fderiv ℝ η x‖^2 ∂μ)) :
    (∫ x in K, ‖fderiv ℝ z x‖^2 ∂μ) ≤ ((C₁+C₂*D^2)*(μ univ).toReal)/(c/2) := by
  have hZE : (∫ x in K, ‖fderiv ℝ z x‖^2 ∂μ) =
      ∫ x in K, η x^2*‖fderiv ℝ z x‖^2 ∂μ := by
    apply setIntegral_congr_fun hK
    intro x hx
    change ‖fderiv ℝ z x‖^2 = η x^2*‖fderiv ℝ z x‖^2
    rw [hOne x hx,one_pow,one_mul]
  have hZ₁ : (∫ x in K, ‖fderiv ℝ z x‖^2 ∂μ) ≤ ∫ x, η x^2*‖fderiv ℝ z x‖^2 ∂μ :=
    hZE.trans_le (setIntegral_le_integral hZ (Eventually.of_forall (fun _ => by positivity)))
  have hCu₀ : ∀ᵐ x ∂μ, η x^2 ≤ 1 := by
    filter_upwards [hη] with x hx
    exact (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (one_pow _)
  have hD₀ : ∀ᵐ x ∂μ, ‖fderiv ℝ η x‖^2 ≤ D^2 :=
    hD.mono (fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hC := integral_mono_ae hCut (integrable_const _) hCu₀
  have hDr := integral_mono_ae hGrad (integrable_const _) hD₀
  rw [integral_const,smul_eq_mul,mul_one] at hC
  rw [integral_const,smul_eq_mul] at hDr
  apply (le_div_iff₀ (half_pos hc)).mpr
  calc
    _ ≤ (c/2)*(∫ x, η x^2*‖fderiv ℝ z x‖^2 ∂μ) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hZ₁ (half_pos hc).le
    _ ≤ _ := hEnergy
    _ ≤ C₁*(μ univ).toReal+C₂*((μ univ).toReal*D^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hC hC₁) (mul_le_mul_of_nonneg_left hDr hC₂)
    _ = _ := by ring

end
end EMClassification
#print axioms EMClassification.horizon_moser_log_energy_to_initial_core