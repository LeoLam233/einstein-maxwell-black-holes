import TOD4_HORIZONTAL_POTGRAD_SAME_FIELD_R2
import integration_tod3.StationaryPhysicalMaxwell
import integration_tod3.RecoveryActualTrueProductOrientedNormalFrame
import integration_tod3.RecoveryActualTheSamePhysicalZeroSpinCostOnTheLocalNativeSectionForcesItsOriginalSpacetimePrimitive
import integration_tod3.StationaryActualLocalPhysicalOutput
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic SpinClifford StationaryRicci StationaryTransform PairedGeometry
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_the_original_stationary_time_axis_is_the_image_of_the_full_shift_and_lapse_in_every_point_matched_normal_tetrad_with_its_own_spatial_shift
    (J:FourMatrix) (N:ℝ) (np:0<N) (ν:E) (X:SpaceModel)
    (time:J 0 0=N⁻¹) (sp:∀i:Ix3,J 0 i.succ=0) (normal:J *ᵥ frameUnit 0=ν.ofLp)
    (x:∀k:Ix3,X k= -N*ν k.succ) (lu:IsUnit (actualRecoveryNativeSpatialFrameBlock J).det):
    let L:=actualRecoveryNativeSpatialFrameBlock J
    J *ᵥ horizontalFrameY N (L⁻¹ *ᵥ X.ofLp)=frameUnit 0:=by
  intro L
  let v:=L⁻¹ *ᵥ X.ofLp
  have lv:L *ᵥ v=X.ofLp:=by change L *ᵥ (L⁻¹ *ᵥ X.ofLp)=X.ofLp;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ lu,Matrix.one_mulVec]
  have col(i:Ix4):J i 0=ν i:=by
    have h:=congrFun normal i
    simpa [Matrix.mulVec,dotProduct,frameUnit,Pi.single_apply,mul_ite] using h
  funext a
  refine Fin.cases ?_ (fun i=>?_) a
  · change (∑k:Ix4,J 0 k*horizontalFrameY N v k)=1
    rw [Fin.sum_univ_succ,time]
    simp only [sp,zero_mul,Finset.sum_const_zero,add_zero]
    exact inv_mul_cancel₀ np.ne'
  · change (∑k:Ix4,J i.succ k*horizontalFrameY N v k)=0
    rw [Fin.sum_univ_succ,col]
    change ν i.succ*N+(L *ᵥ v) i=0
    rw [lv];change ν i.succ*N+X i=0
    rw [x];ring

theorem kn_actual_the_complex_stationary_potential_contraction_in_an_actual_source_chart_gives_both_real_gradient_rows_on_all_original_tangents
    (Z:E→Two) (a:E→ℂ) (z:E) (d:DifferentiableAt ℝ a z)
    (src:iTwo (realToComplexSlot stationTime) (Z z)=chartPotentialOne a z) (v:E):
    fderiv ℝ (fun p=>(a p).re) z v=frameTwoEval (readRealTwo Z z) (frameUnit 0) v.ofLp ∧
    fderiv ℝ (fun p=>(a p).im) z v=frameTwoEval (readImagTwo Z z) (frameUnit 0) v.ofLp:=by
  have rz(i:Ix4):Z z 0 i=dSlot a z i:=by
    simpa [iTwo,realToComplexSlot,stationTime,chartPotentialOne,Fin.sum_univ_succ] using congrFun src i
  have ev (L:E→L[ℝ]ℝ):(∑j:Ix4,v j*L (eAxis j))=L v:=by
    have h:=congrArg L (sum_smul_eAxis v)
    simpa only [map_sum,map_smul,smul_eq_mul] using h
  have form (K:FourMatrix):frameTwoEval K (frameUnit 0) v.ofLp=∑j:Ix4,v j*K 0 j:=by
    simp [frameTwoEval_read,frameUnit,Pi.single_apply,ite_mul]
  constructor
  · rw [←ev (fderiv ℝ (fun p=>(a p).re) z),form]
    apply Finset.sum_congr rfl;intro j _
    change v j*chartPartial (fun p=>(a p).re) z j=v j*(Z z 0 j).re
    rw [actual_re_chartPartial a z j d,rz]
  · rw [←ev (fderiv ℝ (fun p=>(a p).im) z),form]
    apply Finset.sum_congr rfl;intro j _
    change v j*chartPartial (fun p=>(a p).im) z j=v j*(Z z 0 j).im
    rw [actual_im_chartPartial a z j d,rz]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_stationary_time_axis_is_the_image_of_the_full_shift_and_lapse_in_every_point_matched_normal_tetrad_with_its_own_spatial_shift
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_complex_stationary_potential_contraction_in_an_actual_source_chart_gives_both_real_gradient_rows_on_all_original_tangents
