import CLASSIFICATION_TARGET_G_R2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Set q=1/r. After cancelling the lapse and normal, the two radial
polynomials have smooth coefficients at q=0 with an everywhere-positive
denominator. Integrate the one joint continuous function, including both poles. -/
namespace EMClassification.KNParameters
noncomputable section
open Filter MeasureTheory
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 950000

def calibrationCompactSigma (p : KNParameters) (q θ : ℝ) : ℝ :=
  1+p.spin^2*q^2*(Real.cos θ)^2

def calibrationCompactDenom (p : KNParameters) (q θ : ℝ) : ℝ :=
  (1+p.spin^2*q^2)^2 -
    p.spin^2*q^2*(1-2*p.mass*q+(p.spin^2+p.qsq)*q^2)*(Real.sin θ)^2

def calibrationCompactDeriv (p : KNParameters) (q θ : ℝ) : ℝ :=
  4*(1+p.spin^2*q^2)-2*p.spin^2*q^2*(1-p.mass*q)*(Real.sin θ)^2

def calibrationCompactDensity (p : KNParameters) (q θ : ℝ) : ℝ :=
  p.spin*(Real.sin θ)^3*((2*p.mass-p.qsq*q)*p.calibrationCompactDeriv q θ-
    2*p.mass*p.calibrationCompactDenom q θ)/(2*(p.calibrationCompactSigma q θ)^2)

def calibrationCompactMoment (p : KNParameters) (q : ℝ) : ℝ :=
  (1/4:ℝ)*(∫ θ in (0:ℝ)..Real.pi,p.calibrationCompactDensity q θ)

theorem calibration_compact_density_at_zero (p : KNParameters) (θ : ℝ) :
    p.calibrationCompactDensity 0 θ = (3*p.mass*p.spin)*(Real.sin θ)^3 := by
  unfold calibrationCompactDensity calibrationCompactDenom calibrationCompactDeriv calibrationCompactSigma
  ring

theorem calibration_compact_moment_continuous (p : KNParameters) : Continuous p.calibrationCompactMoment := by
  have hc : Continuous (Function.uncurry p.calibrationCompactDensity) := by
    change Continuous (fun v : ℝ×ℝ => p.calibrationCompactDensity v.1 v.2)
    unfold calibrationCompactDensity calibrationCompactDenom calibrationCompactDeriv calibrationCompactSigma
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro x
      positivity
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hc 0 Real.pi)

theorem calibration_compact_moment_at_zero (p : KNParameters) :
    p.calibrationCompactMoment 0 = p.mass*p.spin := by
  have I : (∫ θ in (0:ℝ)..Real.pi,(Real.sin θ)^3) = 4/3 := by
    norm_num [integral_sin_pow_three]
  unfold calibrationCompactMoment
  simp_rw [calibration_compact_density_at_zero]
  rw [intervalIntegral.integral_const_mul,I]
  ring

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.calibration_compact_density_at_zero
#print axioms EMClassification.KNParameters.calibration_compact_moment_continuous
#print axioms EMClassification.KNParameters.calibration_compact_moment_at_zero
