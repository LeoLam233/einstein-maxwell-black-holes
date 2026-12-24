import TOD6_HORIZON_WRITTEN_DUAL_VECTOR
import TOD6_HORIZON_MOSER_ACTUAL_SQUARED_POWER_FDERIV
import TOD6_HORIZON_LOG_VECTOR_CUTOFF_BOUND_R2

open Set Function
open scoped RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- In the same chart and on the true squared-cutoff power test,
the elliptic part of the differentiated positive part has the
favorable sign; no derivative of the bounded drift is taken. -/
theorem horizon_moser_actual_power_flux_bound
    (η z : SpaceModel → ℝ) (p : ℕ) {x : SpaceModel}
    (hη : DifferentiableAt ℝ η x) (hz : ContinuousAt z x)
    (hPlus : DifferentiableAt ℝ (fun y => max 0 (z y)) x)
    (η₀ : 0 ≤ η x)
    (AD J : SpaceModel) {M J₀ : ℝ}
    (hCoer : 0 ≤ inner ℝ AD (horizonWrittenDualVector (fderiv ℝ z x)))
    (hAd : ‖AD‖ ≤ M*‖fderiv ℝ z x‖) (hJ : ‖J‖ ≤ J₀) :
    let W := fun y => 1+max 0 (z y)
    let ψ := fun y => η y^2*W y^p
    let Z := ‖fderiv ℝ z x‖
    let D := ‖fderiv ℝ η x‖
    Neg.neg (inner ℝ (AD+J) (horizonWrittenDualVector (fderiv ℝ ψ x))) ≤
      W x^p*(2*M*η x*Z*D+2*J₀*η x*D+(p:ℝ)*J₀*η x^2*Z) := by
  dsimp only
  let W := fun y => 1+max 0 (z y)
  let Z := horizonWrittenDualVector (fderiv ℝ z x)
  let D := horizonWrittenDualVector (fderiv ℝ η x)
  let DW := if 0 < z x then Z else 0
  have hW : 1 ≤ W x := le_add_of_nonneg_right (le_max_left _ _)
  have hW₀ : 0 ≤ W x := zero_le_one.trans hW
  have hGood : 0 ≤ inner ℝ AD DW := by
    by_cases h : 0 < z x
    · simpa only [DW,ite_eq_left h,Z] using hCoer
    · simp only [DW,ite_eq_right h,inner_zero_right,le_rfl]
  have hDW : ‖DW‖ ≤ ‖Z‖ := by
    by_cases h : 0 < z x
    · simp only [DW,ite_eq_left h,le_rfl]
    · simp only [DW,ite_eq_right h,norm_zero,norm_nonneg]
  have hV : horizonWrittenDualVector (if 0 < z x then fderiv ℝ z x else 0) = DW := by
    by_cases h : 0 < z x
    · simp only [DW,Z,ite_eq_left h]
    · simp only [DW,ite_eq_right h,horizon_written_dual_vector_zero]
  rw [horizon_moser_actual_squared_power_fderiv η z p hη hz hPlus,
    horizon_written_dual_vector_add_smul,hV]
  have hBound := horizon_log_power_cutoff_flux_bound AD J Z DW D η₀
    (pow_nonneg hW₀ p) (pow_nonneg hW₀ (p-1)) (pow_le_pow_right₀ hW (Nat.sub_le _ _))
    (Nat.cast_nonneg p)
    (by simpa only [Z,horizon_written_dual_vector_norm] using hAd) hJ hDW hGood
  simpa only [Z,D,horizon_written_dual_vector_norm,mul_comm,mul_left_comm,mul_assoc] using hBound

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_power_flux_bound