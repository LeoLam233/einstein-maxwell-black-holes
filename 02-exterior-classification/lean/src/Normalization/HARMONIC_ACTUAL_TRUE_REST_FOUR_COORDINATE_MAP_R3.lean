import TOD2_NORM_HARMONIC_ACTUAL_TRUE_REST_AFFINE_FRAME_EQUIV
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_RAW_SAME_FLOWBOX_R3
import TOD2_NORM_HARMONIC_ACTUAL_SMALL_INVERSE_POSITIVE_JACOBIAN_R2

/-! One literal constant rest frame in the native Cartesian
coordinates, with the physical time scale and radius read exactly. -/
namespace EMClassification
open Set Filter Function Matrix
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

def normOriginalRestActualFourFrame (a:ℝ) (a0:0<a) (m:SpaceModel) :
    SpaceTimeModel≃L[ℝ]SpaceTimeModel :=
  normOriginalTailFrame.symm.trans ((normOriginalRestPhysicalFrame a a0 m).trans normOriginalTailFrame)

theorem norm_original_rest_four_inverse_spatial_projection
    (a:ℝ) (a0:0<a) (m:SpaceModel) (z:SpaceTimeModel) :
    normOriginalRestDensitySpatialCL ((normOriginalRestActualFourFrame a a0 m).symm z)=
      (normOriginalRestSpatialFrame m).symm (normOriginalRestDensitySpatialCL z) := by
  rw [←norm_original_tail_frame_symm_space_reads_native_projection,
    ←norm_original_tail_frame_symm_space_reads_native_projection]
  have F : (normOriginalRestActualFourFrame a a0 m).symm z=
      normOriginalTailFrame ((normOriginalRestPhysicalFrame a a0 m).symm (normOriginalTailFrame.symm z)) := rfl
  rw [F,normOriginalTailFrame.symm_apply_apply]
  rfl

theorem norm_original_rest_four_coefficients_are_true_time_scale
    (a:ℝ) (a0:0<a) (m:SpaceModel) :
    (normOriginalRestActualFourFrame a a0 m).symm (eAxis 0)=a⁻¹ • eAxis 0 := by
  have F : (normOriginalRestActualFourFrame a a0 m).symm (eAxis 0)=
      normOriginalTailFrame ((normOriginalRestPhysicalFrame a a0 m).symm (normOriginalTailFrame.symm (eAxis 0))) := rfl
  have E : normOriginalTailFrame (1,0)=eAxis 0 := by
    rw [←norm_original_tail_frame_symm_time_axis,normOriginalTailFrame.apply_symm_apply]
  rw [F,norm_original_tail_frame_symm_time_axis,←E,←map_smul]
  congr 1
  apply Prod.ext
  · change a⁻¹*(1+inner ℝ m (normOriginalRestRankBackwardLinear m 0))=a⁻¹*(1:ℝ)
    rw [map_zero,inner_zero_right,add_zero]
  · change normOriginalRestRankBackwardLinear m 0=a⁻¹ • (0:SpaceModel)
    rw [map_zero,smul_zero]

theorem norm_original_rest_four_inverse_jacobian_is_constant
    (a:ℝ) (a0:0<a) (m:SpaceModel) (x:SpaceTimeModel) :
    actualChartJacobian (normOriginalRestActualFourFrame a a0 m).symm x=
      fluxTransferMatrix (normOriginalRestActualFourFrame a a0 m).symm.toContinuousLinearMap := by
  let A:SpaceTimeModel→L[ℝ]SpaceTimeModel:=(normOriginalRestActualFourFrame a a0 m).symm.toContinuousLinearMap
  ext i j
  calc
    _=(fderiv ℝ (fun y=>A y) x (eAxis j)) i :=
      actual_axis_jacobian (fun y=>A y) x A.differentiableAt i j
    _=(A (eAxis j)) i := by
      change (fderiv ℝ A x (eAxis j)) i=_
      rw [A.hasFDerivAt.fderiv]
    _=_ := (fluxTransferMatrix_apply A i j).symm

end
end EMClassification
#print axioms EMClassification.norm_original_rest_four_inverse_spatial_projection
#print axioms EMClassification.norm_original_rest_four_coefficients_are_true_time_scale
#print axioms EMClassification.norm_original_rest_four_inverse_jacobian_is_constant

