import TOD2_FORWARD_KN_ACTUAL_THE_GLOBAL_RAISED_PHYSICAL_VECTOR_FROM_THE_ORIGINAL_CURVATURE_TWO_FORM_AND_STATIONARY_SHIFT_HAS_IN_EVERY_NORMAL_CHART_T_H2318E41E63_M99
import TOD2_FORWARD_KN_ACTUAL_THE_ORIENTED_CURL_READ_BY_THE_PREFERRED_POSITIVE_SPIN_FRAME_IS_THE_NATIVE_REAL_SPATIAL_CURVATURE_DENSITY_OF_THE_SAME_HORIZONTAL_SECTION_WITHOUT_A_TRIVALIZATION_INPUT_M94
import integration_tod3.RestActualAtlasLapseCurrent
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SwitchedFlux PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000

theorem kn_actual_a_genuine_spatial_orthonormal_Gauss_frame_pushes_X_cross_c_to_exactly_the_original_metric_dual_of_the_true_curvature_two_form_contracted_with_the_same_stationary_shift
    (h Q:SpinRealMatrix) (J:FourMatrix) (X:V3) (hu:IsUnit h.det) (alt:∀i j,Q i j= -Q j i)
    (orth:(actualRecoveryNativeSpatialFrameBlock J).transpose*h*actualRecoveryNativeSpatialFrameBlock J=1)
    (neu:IsUnit (actualRecoveryNativeSpatialFrameBlock J).det):
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let v:=L⁻¹ *ᵥ X
    let cf:=actualRecoveryNativeCurvatureInTrueFrame Q J
    L *ᵥ cross3 v cf=h⁻¹ *ᵥ (Q *ᵥ X):=by
  intro L v cf
  let K:=L.transpose*Q*L
  have qt:Q.transpose= -Q:=by ext i j;exact alt j i
  have kt:K.transpose= -K:=by
    change (L.transpose*Q*L).transpose= -(L.transpose*Q*L)
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,qt]
    simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  have sk(i j:Ix3):K i j= -K j i:=congrArg (fun W:SpinRealMatrix=>W j i) kt
  have read:horizontalCurvatureMatrix cf=K:=by
    change horizontalCurvatureMatrix (horizontalCurvatureDensityRead 1 K)=K
    simpa only [one_smul] using horizontalCurvature_density_read_inverse 1 one_ne_zero K sk
  have vv:L *ᵥ v=X:=by
    change L *ᵥ (L⁻¹ *ᵥ X)=X
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ neu,Matrix.one_mulVec]
  have cv:K *ᵥ v=L.transpose *ᵥ (Q *ᵥ X):=by
    change (L.transpose*Q*L) *ᵥ v=_
    rw [←vv];simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have a:=rest_mass_spatial_raising_same_Gram_recharts h 1 L hu neu orth.symm (Q *ᵥ X)
  have o:((1:SpinRealMatrix)⁻¹)=1:=by
    rw [←Matrix.mul_one ((1:SpinRealMatrix)⁻¹),Matrix.nonsing_inv_mul _ (by simp)]
  rw [o,Matrix.one_mulVec] at a
  rw [←kn_actual_native_curvature_matrix_applied_to_shift_is_its_true_oriented_cross_product,read,cv]
  exact a
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_genuine_spatial_orthonormal_Gauss_frame_pushes_X_cross_c_to_exactly_the_original_metric_dual_of_the_true_curvature_two_form_contracted_with_the_same_stationary_shift
