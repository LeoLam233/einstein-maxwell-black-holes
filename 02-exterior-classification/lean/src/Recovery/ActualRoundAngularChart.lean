import integration_tod3.RecoveryActualRoundAxisHeight
import integration_tod3.RecoveryActualMPOrientedFluxTwo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The actual positive-oriented angular chart of the unit
sphere in the one chosen global axis. Its coefficients are
true derivatives of the trigonometric parametrization and are
the exact angular reads needed by C30R's four-metric inverse. -/
namespace EMClassification.Tod3.Recovery
open PairedGeometry SpinClifford
open scoped BigOperators
noncomputable section

def actualRoundAngularPoint (θ φ : ℝ) : V3 :=
  ![Real.sin θ*Real.cos φ,Real.sin θ*Real.sin φ,Real.cos θ]

def actualRoundAngularTheta (θ φ : ℝ) : V3 :=
  ![Real.cos θ*Real.cos φ,Real.cos θ*Real.sin φ,-Real.sin θ]

def actualRoundAngularPhi (θ φ : ℝ) : V3 :=
  ![-Real.sin θ*Real.sin φ,Real.sin θ*Real.cos φ,0]

theorem actual_round_angular_theta_is_derivative (θ φ : ℝ) :
    HasDerivAt (fun t=>actualRoundAngularPoint t φ) (actualRoundAngularTheta θ φ) θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin θ).mul_const _
  · exact (Real.hasDerivAt_sin θ).mul_const _
  · exact Real.hasDerivAt_cos θ

theorem actual_round_angular_phi_is_derivative (θ φ : ℝ) :
    HasDerivAt (actualRoundAngularPoint θ) (actualRoundAngularPhi θ φ) φ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun t=>Real.sin θ*Real.cos t) (-Real.sin θ*Real.sin φ) φ
    rw [show -Real.sin θ*Real.sin φ=Real.sin θ*(-Real.sin φ) by ring]
    exact (Real.hasDerivAt_cos φ).const_mul _
  · exact (Real.hasDerivAt_sin φ).const_mul _
  · exact hasDerivAt_const φ (Real.cos θ)

theorem actual_round_angular_metric_all_slots (θ φ : ℝ) :
    sq3 (actualRoundAngularPoint θ φ)=1 ∧
    sq3 (actualRoundAngularTheta θ φ)=1 ∧
    sq3 (actualRoundAngularPhi θ φ)=(Real.sin θ)^2 ∧
    dot3 (actualRoundAngularTheta θ φ) (actualRoundAngularPhi θ φ)=0 ∧
    dot3 (actualRoundAngularPoint θ φ) (actualRoundAngularTheta θ φ)=0 ∧
    dot3 (actualRoundAngularPoint θ φ) (actualRoundAngularPhi θ φ)=0 := by
  have T := Real.sin_sq_add_cos_sq θ
  have P := Real.sin_sq_add_cos_sq φ
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩ <;>
    simp only [actualRoundAngularPoint,actualRoundAngularTheta,actualRoundAngularPhi,sq3,dot3,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  · linear_combination (Real.sin θ)^2*P+T
  · linear_combination (Real.cos θ)^2*P+T
  · linear_combination (Real.sin θ)^2*P
  · ring
  · linear_combination (Real.sin θ*Real.cos θ)*P
  · ring

theorem actual_round_angular_oriented_volume (θ φ : ℝ) :
    (actualRecoveryThreeColumns (actualRoundAngularPoint θ φ)
      (actualRoundAngularTheta θ φ) (actualRoundAngularPhi θ φ)).det=Real.sin θ := by
  rw [Matrix.det_fin_three]
  simp only [actualRecoveryThreeColumns,actualRoundAngularPoint,actualRoundAngularTheta,actualRoundAngularPhi,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  have T := Real.sin_sq_add_cos_sq θ
  have P := Real.sin_sq_add_cos_sq φ
  linear_combination Real.sin θ*((Real.sin θ)^2+(Real.cos θ)^2)*P+Real.sin θ*T

theorem actual_round_shift_same_angular_basis (ω θ φ : ℝ) :
    cross3 (![0,0,ω] : V3) (actualRoundAngularPoint θ φ)=ω • actualRoundAngularPhi θ φ := by
  funext i
  fin_cases i <;> simp [cross3,actualRoundAngularPoint,actualRoundAngularPhi,Pi.smul_apply,smul_eq_mul]

theorem actual_round_axis_height_in_oriented_chart (ω θ φ : ℝ) :
    dot3 (![0,0,ω] : V3) (actualRoundAngularPoint θ φ)=ω*Real.cos θ := by
  simp [dot3,actualRoundAngularPoint]

#print axioms actual_round_angular_theta_is_derivative
#print axioms actual_round_angular_phi_is_derivative
#print axioms actual_round_angular_metric_all_slots
#print axioms actual_round_angular_oriented_volume
#print axioms actual_round_shift_same_angular_basis
#print axioms actual_round_axis_height_in_oriented_chart
end
end EMClassification.Tod3.Recovery
