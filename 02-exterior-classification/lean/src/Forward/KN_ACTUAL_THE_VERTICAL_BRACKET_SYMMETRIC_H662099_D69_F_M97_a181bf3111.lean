import TOD2_FORWARD_KN_ACTUAL_THE_PRE_RIGIDITY_HORIZONTAL_SHAPE_DIFFERS_BY_THE_TRACEFREE_HALF_SYMMETRIC_SHIFT_CURL_PRICE_AND_THE_GENUINE_ZERO_FEE_FIRST_REMOVES_C_BEFORE_READING_THE_ORIGINAL_SLICE_SHAPE_M96
import TOD2_FORWARD_KN_ACTUAL_THE_SYMMETRIC_HORIZONTAL_SECOND_FORM_PRICE_IN_THE_TRUE_LOWERED_KOSZUL_ROWS_IS_MINUS_ONE_HALF_OVER_LAPSE_TIMES_THE_SHIFT_SYMMETRIC_WITH_THE_CONTRACTION_OF_THE_REAL_BRACKET_M96
import integration_tod3.RecoveryActualCanonicalNativeStaticGaugeReadsItsCovariantShiftDirectlyFromTheOldMetric
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic SpinClifford PairedGeometry SpinEnd StationaryTransform
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem kn_actual_the_native_antisymmetric_vertical_curvature_applied_to_the_horizontal_shift_in_a_positive_orthonormal_frame_is_its_signed_cross_product_with_the_density_read_from_the_same_matrix
    (Q:Matrix Ix3 Ix3 ℝ) (sk:∀i j,Q i j= -Q j i) (w:V3):
    Q *ᵥ w=cross3 w (horizontalCurvatureDensityRead 1 Q):=by
  have diag(i:Ix3):Q i i=0:=by linarith only [sk i i]
  have s10:=sk 1 0
  have s02:=sk 0 2
  have s21:=sk 2 1
  funext i;fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,horizontalCurvatureDensityRead,horizontalCyclicFirst,horizontalCyclicSecond,cross3,diag,s10,s02,s21] <;> ring

def knActualNativeCovectorSymmetricHalf (X Y:V3) (N:ℝ):Matrix Ix3 Ix3 ℝ:=fun i j=>(X i*Y j+Y i*X j)/(2*N)

theorem kn_actual_congruence_of_a_half_symmetric_pair_is_the_half_symmetric_pair_of_the_two_pulled_covectors_even_for_degenerate_linear_maps
    (L:Matrix Ix3 Ix3 ℝ) (X Y:V3) (N:ℝ):
    L.transpose*knActualNativeCovectorSymmetricHalf X Y N*L=knActualNativeCovectorSymmetricHalf (L.transpose *ᵥ X) (L.transpose *ᵥ Y) N:=by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,knActualNativeCovectorSymmetricHalf,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem kn_actual_a_true_orthonormal_spatial_frame_transforms_the_signed_native_Koszul_bracket_price_into_exactly_one_half_the_shift_cross_oriented_curvature_symmetric_tensor
    (h Q L:Matrix Ix3 Ix3 ℝ) (X:V3) (N:ℝ) (lu:IsUnit L.det) (gram:L.transpose*h*L=1) (sk:Q.transpose= -Q):
    let v:=L⁻¹ *ᵥ X
    let B:=L.transpose*Q*L
    L.transpose*knActualNativeCovectorSymmetricHalf (h *ᵥ X) (Q *ᵥ X) N*L=
      knActualHalfSymmetricShiftCrossCurvaturePrice N v (horizontalCurvatureDensityRead 1 B):=by
  intro v B
  have id:L *ᵥ v=X:=by change L *ᵥ (L⁻¹ *ᵥ X)=X;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ lu,Matrix.one_mulVec]
  have x:L.transpose *ᵥ (h *ᵥ X)=v:=by rw [←id,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,gram,Matrix.one_mulVec]
  have b:L.transpose *ᵥ (Q *ᵥ X)=B *ᵥ v:=by
    change _=(L.transpose*Q*L) *ᵥ v
    calc
      _=L.transpose *ᵥ (Q *ᵥ (L *ᵥ v)):=congrArg (fun w=>L.transpose *ᵥ (Q *ᵥ w)) id.symm
      _=(L.transpose*Q*L) *ᵥ v:=by simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have bt:B.transpose= -B:=by
    change (L.transpose*Q*L).transpose= -_
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,sk]
    change L.transpose*(-Q*L)= -(L.transpose*Q*L)
    simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  have cross:=kn_actual_the_native_antisymmetric_vertical_curvature_applied_to_the_horizontal_shift_in_a_positive_orthonormal_frame_is_its_signed_cross_product_with_the_density_read_from_the_same_matrix B (fun i j=>congrArg (fun A:Matrix Ix3 Ix3 ℝ=>A j i) bt) v
  rw [kn_actual_congruence_of_a_half_symmetric_pair_is_the_half_symmetric_pair_of_the_two_pulled_covectors_even_for_degenerate_linear_maps,x,b,cross]
  ext i j
  change (v i*(cross3 v (horizontalCurvatureDensityRead 1 B)) j+(cross3 v (horizontalCurvatureDensityRead 1 B)) i*v j)/(2*N)=(v i*(cross3 v (horizontalCurvatureDensityRead 1 B)) j+v j*(cross3 v (horizontalCurvatureDensityRead 1 B)) i)/(2*N)
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_true_orthonormal_spatial_frame_transforms_the_signed_native_Koszul_bracket_price_into_exactly_one_half_the_shift_cross_oriented_curvature_symmetric_tensor
