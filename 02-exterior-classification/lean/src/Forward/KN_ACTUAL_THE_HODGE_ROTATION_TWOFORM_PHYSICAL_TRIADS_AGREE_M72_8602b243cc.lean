import TOD2_FORWARD_KN_ACTUAL_THE_HALF_EXTERIOR_IN_THE_ORIGINAL_POSITIVE_TRIAD_READS_THE_GENUINE_ANGULAR_HEIGHT_IN_ITS_MASS_DEPENDENT_RAW_ROUND_COORDINATES_M64
import integration_tod3.RecoveryActualRotationFlatKillingGerm
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Tod4 PairedGeometry
open scoped Topology Matrix BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem kn_actual_the_real_density_weighted_flux_of_the_original_electric_covector_is_natural_under_every_positive_spatial_Jacobian_even_between_different_orthonormal_triads
    (h J:SpinRealMatrix) (e:Tangent) (hd:0<h.det) (jp:0<J.det):
    let k:=J.transpose*h*J
    let d:=J.transpose *ᵥ e
    J.transpose*(Real.sqrt h.det • knActualPhysicalSpinFluxMatrix (h⁻¹ *ᵥ e))*J=
      Real.sqrt k.det • knActualPhysicalSpinFluxMatrix (k⁻¹ *ᵥ d):=by
  intro k d
  have kh:k.det=J.det^2*h.det:=by dsimp only [k];rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose];ring
  have ku:IsUnit k.det:=isUnit_iff_ne_zero.mpr (kh.trans_ne (mul_pos (sq_pos_of_pos jp) hd).ne')
  have ju:IsUnit J.transpose.det:=by rw [Matrix.det_transpose];exact isUnit_iff_ne_zero.mpr jp.ne'
  have hu:IsUnit h.det:=isUnit_iff_ne_zero.mpr hd.ne'
  let w:=k⁻¹ *ᵥ d
  have kw:k *ᵥ w=d:=by change k *ᵥ (k⁻¹ *ᵥ d)=d;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ku,Matrix.one_mulVec]
  have jt:J.transpose *ᵥ (h *ᵥ (J *ᵥ w))=J.transpose *ᵥ e:=by
    change (J.transpose*h*J) *ᵥ w=J.transpose *ᵥ e at kw
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec] at kw
    exact kw
  have he:h *ᵥ (J *ᵥ w)=e:=by
    have cancel (u:Tangent):J.transpose⁻¹ *ᵥ (J.transpose *ᵥ u)=u:=by rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ju,Matrix.one_mulVec]
    exact ((cancel _).symm.trans (congrArg (fun v:Tangent=>J.transpose⁻¹ *ᵥ v) jt)).trans (cancel _)
  have v:J *ᵥ w=h⁻¹ *ᵥ e:=by
    conv_rhs=>rw [←he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]
  have sq:Real.sqrt k.det=Real.sqrt h.det*J.det:=by
    rw [kh,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq jp.le,mul_comm]
  rw [Matrix.mul_smul,Matrix.smul_mul,←v,kn_actual_any_three_dimensional_jacobian_pulls_back_the_area_matrix_of_its_image_vector_with_its_signed_determinant,smul_smul,sq]

theorem kn_actual_a_measured_half_exterior_on_the_old_original_room_is_the_true_half_exterior_in_any_positive_round_latitude_relabeling_without_a_new_Killing_or_Hodge_equation
    (f:SpaceModel→SpaceModel) (ξ:SpaceModel→Tangent) (x:SpaceModel) (h:SpinRealMatrix) (e:Tangent) (b:ℝ)
    (fs:ContDiffAt ℝ 2 f x) (jp:0<(SpatialChartCovariance.actualChartJacobian f x).det)
    (xs:∀i,DifferentiableAt ℝ (fun y=>ξ y i) (f x))
    (hs:∀i j,h i j=h j i) (hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v)
    (hd:0<h.det):
    let J:=SpatialChartCovariance.actualChartJacobian f x
    let k:=J.transpose*h*J
    let d:=J.transpose *ᵥ e
    let R:=actualRecoveryRotationHalfExterior ξ (f x)
    let A:=actualSpinFrame h
    A.transpose*R*A=b • knActualPhysicalSpinFluxMatrix (A.transpose *ᵥ e) →
    actualRecoveryRotationHalfExterior (actualRecoveryCovectorPull f ξ) x=
      b • (Real.sqrt k.det • knActualPhysicalSpinFluxMatrix (k⁻¹ *ᵥ d)):=by
  intro J k d R A measured
  have sk:=kn_actual_the_measured_spatial_half_exterior_equality_in_one_positive_triad_gives_literal_flux_on_every_original_coordinate_pair R h e b hs hp measured
  have t:=actual_recovery_rotation_half_exterior_pulls_through_true_chart (fun _=>(1:SpinRealMatrix)) f ξ x fs
    (isUnit_iff_ne_zero.mpr jp.ne') (Filter.Eventually.of_forall (fun _=>Matrix.transpose_one)) (by simp)
    (fun _ _=>differentiableAt_const _) xs
  have v:actualRecoveryRotationHalfExterior (actualRecoveryCovectorPull f ξ) x=J.transpose*R*J:=by
    simpa only [J,R] using t
  rw [v,sk,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun B:SpinRealMatrix=>b • B)
    (kn_actual_the_real_density_weighted_flux_of_the_original_electric_covector_is_natural_under_every_positive_spatial_Jacobian_even_between_different_orthonormal_triads h J e hd jp)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_real_density_weighted_flux_of_the_original_electric_covector_is_natural_under_every_positive_spatial_Jacobian_even_between_different_orthonormal_triads
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_measured_half_exterior_on_the_old_original_room_is_the_true_half_exterior_in_any_positive_round_latitude_relabeling_without_a_new_Killing_or_Hodge_equation
