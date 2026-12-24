import TOD2_FORWARD_KN_ACTUAL_THE_FULL_ORIGINAL_LAPSE_GRADIENT_OF_THE_UNINTEGRATED_HORIZONTAL_SECTION_IS_PAID_BY_ITS_TRUE_TIME_EXTERIOR_AND_ITS_NONZERO_NATIVE_SLICE_SECOND_FORM_BEFORE_ANY_GAUSS_RIGIDITY_M94
import TOD2_FORWARD_KN_ACTUAL_THE_UNIQUE_NATIVE_POSITIVE_TRIANGULAR_SPIN_FRAME_OF_THE_REAL_SECTION_AND_THE_TRUE_GRAPH_NORMAL_FORM_A_SINGLE_FUTURE_HOD_HD641CF5D48_M94
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_ROTATING_ZERO_BUDGET_FORCES_THE_MASS_GAP_DIFFERENTIAL_N_DN_EQUALS_P_DP_WITHOUT_ANY_LAPSE_OR_ELECTRIC_REGISTRATION_ON_THE_ORIGINAL_SECTION_M48
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_native_horizontal_lapse_gradient_and_Killing_exterior_transform_to_the_genuine_frame_with_the_same_slice_second_form_and_spatial_shift
    (ℓ:E→L[ℝ]ℝ) (R:Cov2) (x ν:E) (K:SpinRealMatrix) (Y:V3) (J:FourMatrix)
    (sp:∀i:Ix3,J 0 i.succ=0) (nm:J *ᵥ frameUnit 0=ν.ofLp)
    (lu:IsUnit (actualRecoveryNativeSpatialFrameBlock J).det)
    (unit:∀i:Ix3,ℓ (eAxis i.succ)= -chartB R x (eAxis i.succ) ν/2-matrixAt K Y i):
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let X:=L⁻¹ *ᵥ Y
    ∀i:Ix3,ℓ (WithLp.toLp 2 (J *ᵥ frameUnit i.succ))=
      -(J.transpose*R x*J) i.succ 0/2-matrixAt (L.transpose*K*L) X i:=by
  intro L X i
  let v:=WithLp.toLp 2 (J *ᵥ frameUnit i.succ)
  have col(k:Ix4):v k=J k i.succ:=by
    change (∑a:Ix4,J k a*frameUnit i.succ a)=J k i.succ
    simp [frameUnit,Pi.single_apply,mul_ite]
  have sub:v=∑k:Ix3,L k i • eAxis k.succ:=by
    calc
      v=∑k:Ix4,v k • eAxis k:=(sum_smul_eAxis v).symm
      _=_:=by rw [Fin.sum_univ_succ,col,sp,zero_smul,zero_add];exact Finset.sum_congr rfl (fun k _=>congrArg (fun t:ℝ=>t • eAxis k.succ) (col k.succ))
  have r:chartB R x v ν=(J.transpose*R x*J) i.succ 0:=by
    have native:=frameTwoEval_pull J (R x) (frameUnit i.succ) (frameUnit 0)
    rw [nm,kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors] at native
    change frameTwoEval (J.transpose*R x*J) (frameUnit i.succ) (frameUnit 0)=chartB R x v ν at native
    rw [←native]
    simp [frameTwoEval_read,frameUnit,Pi.single_apply,ite_mul,mul_ite]
  have lx:L *ᵥ X=Y:=by change L *ᵥ (L⁻¹ *ᵥ Y)=Y;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ lu,Matrix.one_mulVec]
  have kprice:matrixAt (L.transpose*K*L) X i=∑j:Ix3,L j i*matrixAt K Y j:=by
    change ((L.transpose*K*L) *ᵥ X) i=(L.transpose *ᵥ (K *ᵥ Y)) i
    rw [←Matrix.mulVec_mulVec,lx,Matrix.mulVec_mulVec]
  have ex:chartB R x v ν=∑j:Ix3,L j i*chartB R x (eAxis j.succ) ν:=by
    rw [sub,map_sum,_root_.sum_apply]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  change ℓ v=_;rw [←r,ex,kprice,sub,map_sum]
  simp only [map_smul,smul_eq_mul,unit,Fin.sum_univ_three];ring

theorem kn_actual_the_true_unintegrated_spatial_lapse_in_each_regular_original_Ernst_chart_has_its_full_normal_coordinate_lapse_derivative_and_ordinary_original_slice_shape_before_any_rigidity
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (y:E) (hy:y∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U w t
    let N:=restMassTrueGraphLapse G
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let X:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp
    let Ks:=L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L
    (∀u:Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) u) →
      ∀i:Ix3,fderiv ℝ N y (WithLp.toLp 2 (J *ᵥ frameUnit i.succ))=
        -(J.transpose*writtenKillingTwo G (fun _=>eAxis 0) y*J) i.succ 0/2-matrixAt Ks X i:=by
  intro U t w G N J L X Ks pos
  let n:=restMassTrueGraphNormal G y
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have sy:=(actual_registered_metric_symmetry g U w P.gSymm t y)
  have hd:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y (conn y hy) (lor y hy) sy pos).1
  obtain ⟨nd,_,_,_,norm⟩:=kn_actual_a_single_original_positive_spatial_minor_gives_a_true_ambient_regular_lapse_and_fully_lowered_unit_normal_germ G Ω P.ernst.isOpen gs lor conn y hy hd
  have st:=(kn_actual_every_coefficient_of_the_true_canonical_rotating_metric_is_stationary_on_the_same_original_chart Ω g Er Φ F H P safe).1
  have unit(i:Ix3):=kn_actual_the_full_native_lapse_differential_measures_the_true_Killing_exterior_and_the_ordinary_nonzero_original_slice_second_form_applied_to_the_same_physical_shift G Ω P.ernst.isOpen y hy (conn y hy) st i (nd.differentiableAt (by simp)) norm
  obtain ⟨_,plus,_,sp,normJ,_⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G y (conn y hy) (lor y hy) sy pos
  have lu:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J 1 (by simpa only [one_mul] using plus) sp
  exact kn_actual_the_native_horizontal_lapse_gradient_and_Killing_exterior_transform_to_the_genuine_frame_with_the_same_slice_second_form_and_spatial_shift (fderiv ℝ N y) (writtenKillingTwo G (fun _=>eAxis 0)) y n (knActualNativeOriginalSliceCoordinateShape G y) (actualRecoveryTrueProductShift G y).ofLp J sp normJ lu unit

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_unintegrated_spatial_lapse_in_each_regular_original_Ernst_chart_has_its_full_normal_coordinate_lapse_derivative_and_ordinary_original_slice_shape_before_any_rigidity
