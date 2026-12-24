import TOD2_FORWARD_KN_ACTUAL_THE_VERTICAL_BRACKET_SECOND_FORM_PRICE_IN_ARBITRARY_NATIVE_SPATIAL_COORDINATES_IS_THE_CORRECTLY_ORIENTED_HALF_SYMMETRIC_H662099D69F_M97
import TOD2_FORWARD_KN_ACTUAL_THE_CLOCK_COLUMN_AND_TRUE_SHIFT_OF_THE_NORMAL_TETRAD_EVALUATE_BOTH_REAL_DERIVATIVES_OF_THE_ACTUAL_COMPLEX_STATIONARY_POTENTIAL_IN_EVERY_ORIGINAL_SPATIAL_LEG_M95
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRicci StationaryTransform
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_actual_the_mixed_normal_row_of_the_real_vertical_curvature_in_the_same_stationary_tetrad_is_minus_the_spatial_shift_cross_its_own_density_over_lapse_from_its_true_time_kernel
    (Ω J:FourMatrix) (N:ℝ) (X:V3) (np:0<N)
    (zero:∀i,Ω i 0=0) (sk:Ω.transpose= -Ω)
    (time:J *ᵥ horizontalFrameY N X=frameUnit 0):
    let A:=J.transpose*Ω*J
    let B:=A.submatrix Fin.succ Fin.succ
    let c:=horizontalCurvatureDensityRead 1 B
    ∀i:Ix3,A i.succ 0= -(cross3 X c i)/N:=by
  intro A B c
  have si:A.transpose= -A:=by
    unfold A
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,sk]
    noncomm_ring
  have cross:=kn_actual_the_native_antisymmetric_vertical_curvature_applied_to_the_horizontal_shift_in_a_positive_orthonormal_frame_is_its_signed_cross_product_with_the_density_read_from_the_same_matrix B (fun i j=>congrArg (fun W:FourMatrix=>W j.succ i.succ) si) X
  have z:Ω *ᵥ frameUnit 0=0:=by
    funext i
    simp [Matrix.mulVec,dotProduct,frameUnit,Pi.single_apply,mul_ite,zero]
  have v:A *ᵥ horizontalFrameY N X=0:=by
    unfold A
    rw [←Matrix.mulVec_mulVec,time,←Matrix.mulVec_mulVec,z,Matrix.mulVec_zero]
  intro i
  have row:=congrFun v i.succ
  change (∑k:Ix4,A i.succ k*horizontalFrameY N X k)=0 at row
  rw [Fin.sum_univ_succ] at row
  change A i.succ 0*N+(B *ᵥ X) i=0 at row
  rw [cross] at row
  apply (eq_div_iff np.ne').2
  linarith only [row]

theorem kn_actual_a_physical_vertical_Killing_correction_measured_in_its_orthonormal_section_frame_has_the_entire_signed_curl_term_for_the_nonstatic_original_Dirac_lapse_row
    (G V Ω J:FourMatrix) (N g₀:ℝ) (X:V3) (np:0<N)
    (zero:∀i,Ω i 0=0) (sk:Ω.transpose= -Ω)
    (time:J *ᵥ horizontalFrameY N X=frameUnit 0) (exterior:G=V+g₀ • Ω):
    let B:=(J.transpose*Ω*J).submatrix Fin.succ Fin.succ
    let c:=horizontalCurvatureDensityRead 1 B
    ∀i:Ix3,(J.transpose*G*J) i.succ 0=(J.transpose*V*J) i.succ 0-g₀*cross3 X c i/N:=by
  intro B c i
  have r:=kn_actual_the_mixed_normal_row_of_the_real_vertical_curvature_in_the_same_stationary_tetrad_is_minus_the_spatial_shift_cross_its_own_density_over_lapse_from_its_true_time_kernel Ω J N X np zero sk time i
  rw [exterior,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,r]
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_physical_vertical_Killing_correction_measured_in_its_orthonormal_section_frame_has_the_entire_signed_curl_term_for_the_nonstatic_original_Dirac_lapse_row
