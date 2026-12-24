import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_CLOCK_R2
import CHRONOLOGY_NORMALIZED_ACTUAL_INTERVAL_R2

open Set Function
open scoped Topology
namespace EMClassification

theorem horizon_actual_affine_clock_has_local_original_inverse
    (κ : ℝ → ℝ) (hκ : Continuous κ) {a b : ℝ} (hab : a < b) :
    let Φ := horizonGeneratorAffineClock κ
    let P := horizonGeneratorAffineFactor κ
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧
      (∀ t ∈ Icc (Φ a) (Φ b), ψ t ∈ Icc a b ∧ Φ (ψ t) = t) ∧
      ∀ t ∈ Ioo (Φ a) (Φ b), ψ t ∈ Ioo a b ∧ HasDerivAt ψ (P (ψ t))⁻¹ t := by
  let Φ := horizonGeneratorAffineClock κ
  let P := horizonGeneratorAffineFactor κ
  have hD (s : ℝ) : HasDerivAt Φ (P s) s := horizon_generator_affine_clock_derivative κ hκ s
  have hC : Continuous Φ := continuous_iff_continuousAt.mpr fun s => (hD s).continuousAt
  exact trueTemporalParameterInverse hab hC.continuousOn (fun s _ => hD s)
    (fun s _ => horizon_generator_affine_factor_positive κ s)

/-- In the same actual parameter transformation, r=P(s)u(t), Θ=ds/dt,
the derivative read in affine time is exactly P·u' + κu. -/
theorem horizon_actual_affine_height_inverse_derivative
    (κ : ℝ → ℝ) (hκ : Continuous κ) (u ψ : ℝ → ℝ)
    (t du : ℝ)
    (hU : HasDerivAt u du t)
    (hψ : HasDerivAt ψ (horizonGeneratorAffineFactor κ (ψ t))⁻¹ t) :
    HasDerivAt (fun s => horizonGeneratorAffineFactor κ (ψ s) * u s)
      (horizonGeneratorAffineFactor κ (ψ t)*du + κ (ψ t)*u t) t := by
  let P := horizonGeneratorAffineFactor κ
  have hP := (horizon_generator_affine_factor_derivative κ hκ (ψ t)).comp t hψ
  have hp (s : ℝ) : 0 < P s := horizon_generator_affine_factor_positive κ s
  have hP' : HasDerivAt (P ∘ ψ) (κ (ψ t)) t := by
    change HasDerivAt (P ∘ ψ) (κ (ψ t)*P (ψ t)*(P (ψ t))⁻¹) t at hP
    rwa [mul_assoc,mul_inv_cancel₀ (hp (ψ t)).ne',mul_one] at hP
  have h := hP'.mul hU
  exact h.congr_deriv (add_comm _ _)

end EMClassification
#print axioms EMClassification.horizon_actual_affine_clock_has_local_original_inverse
#print axioms EMClassification.horizon_actual_affine_height_inverse_derivative