import TOD2_FORWARD_KN_ACTUAL_THE_ONE_DIMENSIONFUL_ORIGINAL_DEVELOPMENT_AND_THE_ACTUALLY_PULLED_SHIFT_ONEFORM_PROVE_RADIAL_TANGENCY_FOR_THE_SAME_DEVELOPED_VECTOR_WITHOUT_A_UNIT_MASS_CHART_M63
import integration_tod3.RecoveryActualFlatRefinementSameOriginalAtlas
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 PairedGeometry SpatialChartCovariance SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000

theorem kn_actual_the_same_physical_developments_forward_Gram_computes_its_entire_inverse_coordinate_metric_in_the_true_shell_without_a_second_isometry_assumption
    (Y f:SpaceModel→SpaceModel) (g:SpatialCov2) (z:SpaceModel)
    (yd:DifferentiableAt ℝ Y (f z)) (fd:DifferentiableAt ℝ f z) (inv:Y∘f=ᶠ[𝓝 z]id)
    (gram:(actualNativeSpatialJacobian Y (f z)).transpose*actualNativeSpatialJacobian Y (f z)=g (f z)):
    actualCoordinatePull f g z=1:=by
  let A:=actualNativeSpatialJacobian Y (f z)
  let J:=actualNativeSpatialJacobian f z
  have join:A*J=1:=by
    rw [←actual_recovery_native_jacobian_of_composition Y f z yd fd]
    change actualSpatialTransferMatrix (fderiv ℝ (Y∘f) z)=1
    rw [inv.fderiv_eq,(hasFDerivAt_id (𝕜:=ℝ) z).fderiv]
    ext i j
    rw [actual_spatial_transfer_axis]
    change (endUnitAxis j) i=(1:SpinRealMatrix) i j
    simp [endUnitAxis,Matrix.one_apply,eq_comm]
  have cj:actualChartJacobian f z=J:=by
    ext i j
    rw [actual_axis_jacobian f z fd]
    exact (actual_spatial_transfer_axis (fderiv ℝ f z) i j).symm
  change (actualChartJacobian f z).transpose*g (f z)*actualChartJacobian f z=1
  rw [cj,←gram]
  change J.transpose*(A.transpose*A)*J=1
  calc
    _=(A*J).transpose*(A*J):=by rw [Matrix.transpose_mul];noncomm_ring
    _=1:=by rw [join,Matrix.transpose_one,one_mul]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_physical_developments_forward_Gram_computes_its_entire_inverse_coordinate_metric_in_the_true_shell_without_a_second_isometry_assumption
