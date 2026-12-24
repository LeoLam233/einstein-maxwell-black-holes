import TOD6_HORIZON_RESTRICT_SAME_BASE_FLUX

open Set Function MeasureTheory
namespace EMClassification
noncomputable section

theorem horizon_integral_eq_restrict_of_vanishes_off
    (μ : Measure SpaceModel) (f : SpaceModel → ℝ) {K : Set SpaceModel}
    (hK : MeasurableSet K) (hOff : ∀ x ∉ K, f x = 0) :
    (∫ x, f x ∂μ) = ∫ x in K, f x ∂μ := by
  have hEq : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,hOff x hx]
  rw [← integral_indicator hK,hEq]

theorem horizon_integral_true_fderiv_square_restrict
    (μ : Measure SpaceModel) (u : SpaceModel → ℝ) {K : Set SpaceModel}
    (hK : MeasurableSet K) (hU : tsupport u ⊆ K) :
    (∫ x, ‖fderiv ℝ u x‖^2 ∂μ) = ∫ x in K, ‖fderiv ℝ u x‖^2 ∂μ := by
  apply horizon_integral_eq_restrict_of_vanishes_off μ _ hK
  intro x hx
  have hZ := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ u)
    (fun h => hx (hU ((tsupport_fderiv_subset ℝ) h)))
  rw [hZ,norm_zero,zero_pow (n:=2) (by decide)]

theorem horizon_integral_moser_power_term_bounds
    (μ : Measure SpaceModel) {K : Set SpaceModel} (W η : SpaceModel → ℝ)
    (p : ℕ) {D : ℝ} (_hD : 0 ≤ D)
    (hW : ∀ x ∈ K, 0 ≤ W x) (hη : ∀ x ∈ K, 0 ≤ η x ∧ η x ≤ 1)
    (hηD : ∀ x ∈ K, ‖fderiv ℝ η x‖ ≤ D)
    (hK : MeasurableSet K)
    (hI : IntegrableOn (fun x => W x^p) K μ)
    (hI₁ : IntegrableOn (fun x => W x^p*η x^2) K μ)
    (hI₂ : IntegrableOn (fun x => W x^p*‖fderiv ℝ η x‖^2) K μ) :
    (∫ x in K, W x^p*η x^2 ∂μ) ≤ (∫ x in K, W x^p ∂μ) ∧
    (∫ x in K, W x^p*‖fderiv ℝ η x‖^2 ∂μ) ≤ D^2*(∫ x in K, W x^p ∂μ) := by
  have hT₁ : ∀ᵐ x ∂(μ.restrict K), W x^p*η x^2 ≤ W x^p := by
    filter_upwards [ae_restrict_mem hK] with x hx
    have h2 : η x^2 ≤ 1 := (pow_le_pow_left₀ (hη x hx).1 (hη x hx).2 2).trans_eq (one_pow _)
    exact mul_le_of_le_one_right (pow_nonneg (hW x hx) _) h2
  have hT₂ : ∀ᵐ x ∂(μ.restrict K), W x^p*‖fderiv ℝ η x‖^2 ≤ D^2*W x^p := by
    filter_upwards [ae_restrict_mem hK] with x hx
    rw [mul_comm (D^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hηD x hx) _) (pow_nonneg (hW x hx) _)
  exact ⟨integral_mono_ae hI₁ hI hT₁,
    (integral_mono_ae hI₂ (hI.const_mul _) hT₂).trans_eq (integral_const_mul _ _)⟩

end
end EMClassification
#print axioms EMClassification.horizon_integral_eq_restrict_of_vanishes_off
#print axioms EMClassification.horizon_integral_true_fderiv_square_restrict
#print axioms EMClassification.horizon_integral_moser_power_term_bounds