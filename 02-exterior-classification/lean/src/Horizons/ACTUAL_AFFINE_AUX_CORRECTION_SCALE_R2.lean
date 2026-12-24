import TOD6_HORIZON_ACTUAL_AFFINE_AUX_SPEED_DERIVATIVE_R4
import TOD6_HORIZON_ACTUAL_AFFINE_TO_AUX_REPARAM_JET

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The auxiliary correction after changing the affine length
equals the very correction used in the original normalized
null spray. Both the Christoffel term and metric derivative use
the same physical affine velocity. -/
theorem horizon_actual_affine_auxiliary_correction_matches
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear) (x v : SpaceTimeModel)
    (hPos : 0 < A x v v) :
    let a := Real.sqrt (A x v v)
    let d := (fderiv ℝ A x v v v - 2*A x (chartGamma G x v v) v)/(2*a)
    let w := a⁻¹ • v
    horizonNullAuxiliarySpeedCorrection G A x w = -d/a^2 := by
  dsimp only
  let B := A x
  let a := Real.sqrt (B v v)
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr hPos).ne'
  have hsq : a^2 = B v v := Real.sq_sqrt hPos.le
  change horizonNullAuxiliarySpeedCorrection G A x (a⁻¹ • v) =
    -((fderiv ℝ A x v v v - 2*B (chartGamma G x v v) v)/(2*a))/a^2
  unfold horizonNullAuxiliarySpeedCorrection
  simp only [map_smul,smul_apply,smul_eq_mul]
  change (a⁻¹ * (a⁻¹ * (a⁻¹ * B (chartGamma G x v v) v)) -
     (a⁻¹ * (a⁻¹ * (a⁻¹ * fderiv ℝ A x v v v))) / 2) /
       (a⁻¹ * (a⁻¹ * B v v)) = _
  rw [← hsq]
  field_simp
  ring

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_auxiliary_correction_matches
