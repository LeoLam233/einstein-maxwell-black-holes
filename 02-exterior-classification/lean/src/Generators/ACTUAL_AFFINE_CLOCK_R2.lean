import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory
namespace EMClassification
noncomputable section

def horizonGeneratorAffineFactor (κ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (∫ t in (0:ℝ)..s, κ t)

def horizonGeneratorAffineClock (κ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..s, horizonGeneratorAffineFactor κ t

theorem horizon_generator_affine_factor_positive (κ : ℝ → ℝ) (s : ℝ) :
    0 < horizonGeneratorAffineFactor κ s :=
  Real.exp_pos _

theorem horizon_generator_affine_factor_derivative (κ : ℝ → ℝ) (hκ : Continuous κ) (s : ℝ) :
    HasDerivAt (horizonGeneratorAffineFactor κ) (κ s*horizonGeneratorAffineFactor κ s) s := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (hκ.intervalIntegrable 0 s) (hκ.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (by simp)) hκ.continuousAt
  change HasDerivAt (fun q => Real.exp (∫ t in (0:ℝ)..q, κ t))
    (κ s * Real.exp (∫ t in (0:ℝ)..s, κ t)) s
  simpa only [mul_comm] using h.exp

theorem horizon_generator_affine_clock_derivative (κ : ℝ → ℝ) (hκ : Continuous κ) (s : ℝ) :
    HasDerivAt (horizonGeneratorAffineClock κ) (horizonGeneratorAffineFactor κ s) s := by
  have hP : Continuous (horizonGeneratorAffineFactor κ) :=
    continuous_iff_continuousAt.mpr fun u =>
      (horizon_generator_affine_factor_derivative κ hκ u).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right
    (hP.intervalIntegrable 0 s) (hP.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (by simp)) hP.continuousAt

theorem horizon_generator_actual_height_change (κ u : ℝ → ℝ) (hκ : Continuous κ)
    (s du : ℝ) (hU : HasDerivAt u du s) :
    HasDerivAt (fun t => horizonGeneratorAffineFactor κ t*u t)
      (horizonGeneratorAffineFactor κ s*du +
        κ s*(u s)*horizonGeneratorAffineFactor κ s) s := by
  have h := (horizon_generator_affine_factor_derivative κ hκ s).mul hU
  convert h using 1
  ring

end
end EMClassification
#print axioms EMClassification.horizon_generator_affine_factor_derivative
#print axioms EMClassification.horizon_generator_affine_clock_derivative
#print axioms EMClassification.horizon_generator_actual_height_change
