import Mathlib.Analysis.Calculus.Deriv.Inv
import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_CLOCK_LOCAL_PULLBACK

open Function
namespace EMClassification

/-- Read the actual height and original lifted path velocity in the
    affine clock; the radial velocity includes the cancelling κ term. -/
theorem horizon_actual_lift_reparametrized_height_derivative
    (κ : ℝ → ℝ) (hκ : Continuous κ)
    (S r ψ : ℝ → ℝ) (t σ R' ζ : ℝ)
    (hS : HasDerivAt S σ (ψ t)) (hr : HasDerivAt r R' (ψ t))
    (hψ : HasDerivAt ψ ζ t)
    (hClock : horizonGeneratorAffineFactor κ (S (ψ t)) * σ * ζ = 1) :
    let P := horizonGeneratorAffineFactor κ
    let u := fun q => r (ψ q) / P (S (ψ q))
    HasDerivAt u ((R' * ζ - κ (S (ψ t)) * u t) / P (S (ψ t))) t := by
  dsimp only
  let P := horizonGeneratorAffineFactor κ
  have hPP := horizon_generator_affine_factor_derivative κ hκ (S (ψ t))
  have hSp := hS.comp t hψ
  have hP := hPP.comp t hSp
  have hc : κ (S (ψ t)) * P (S (ψ t)) * (σ * ζ) = κ (S (ψ t)) := by
    calc
      _ = κ (S (ψ t)) * (P (S (ψ t)) * σ * ζ) := by ring
      _ = _ := by rw [hClock, mul_one]
  have hP' : HasDerivAt (fun q => P (S (ψ q))) (κ (S (ψ t))) t := by
    exact hP.congr_deriv hc
  have hp := (horizon_generator_affine_factor_positive κ (S (ψ t))).ne'
  apply ((hr.comp t hψ).div hP' hp).congr_deriv
  change (R' * ζ * P (S (ψ t)) - r (ψ t) * κ (S (ψ t))) / P (S (ψ t)) ^ 2 =
    (R' * ζ - κ (S (ψ t)) * (r (ψ t) / P (S (ψ t)))) / P (S (ψ t))
  change P (S (ψ t)) ≠ 0 at hp
  field_simp [hp]

end EMClassification
#print axioms EMClassification.horizon_actual_lift_reparametrized_height_derivative