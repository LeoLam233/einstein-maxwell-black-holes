import TOD2_FORWARD_KN_ACTUAL_A_TRUE_TWO_FORM_WITH_NO_MIXED_NORMAL_SCREEN_SLOT_ON_AN_ORIGINAL_NULL_PAIR_HAS_THE_SAME_ZERO_MIXED_ROWS_IN_ITS_GENUINE_COORDINATE_HODGE_WITHOUT_AN_ORTHONORMAL_CHART_M101
import TOD6_OTHER_END_ACTUAL_SAME_LIP_EXACT_DIFFERENTIAL_KERNEL
import TOD6_OTHER_END_ACTUAL_AT_THE_SHARED_REAL_CORNER_ITSELF_BOTH_ORIGINAL_SHEET_PARAMETRIZATIONS_READ_THE_TRUE_NULL_VELOCITY_OF_THEIR_SPATIAL_AXES_IN_THE_SAME_AMBIENT_SPACETIME_CHART
import TOD6_OTHER_END_ACTUAL_ON_EACH_ORIGINAL_SELECTED_PHYSICAL_CORNER_THE_FUTURE_UPPER_AND_PAST_LOWER_NULL_AXES_BOTH_ENTER_THE_REAL_POSITIVE_GAP_STRICTLY_AND_ARE_TRANSVERSE_TO_THE_SAME_TRUE_CORNER_SURFACE_R2
import TOD6_OTHER_END_ACTUAL_ORIGINAL_LIP_TWO_COORDINATE_BASIS
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 Tod3.Recovery
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel

theorem ClassificationInput.OriginalOneSideCornerJetBox.kn_actual_each_original_selected_corner_chamber_transfers_zero_mixed_components_of_any_actual_spacetime_two_form_to_its_true_native_Hodge_using_the_whole_spacelike_lip_and_both_of_its_own_physical_null_axes
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (F:Cov2) (s:ℝ) (sg:s=1 ∨ s= -1):
    let V:=OriginalCornerTransversePlane D.axis
    let z:=extChartAt STModel p p
    let J:=fun y:V=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let k:=D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0
    let l:=D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0
    (∀u v:E,chartB F z u v= -chartB F z v u) →
    (∀u:V,chartB F z k (fderiv ℝ J 0 u)=0 ∧ chartB F z l (fderiv ℝ J 0 u)=0) →
    ∀u:V,chartB (writtenFixedHodge (coordTensor H.g p) F s) z k (fderiv ℝ J 0 u)=0 ∧
      chartB (writtenFixedHodge (coordTensor H.g p) F s) z l (fderiv ℝ J 0 u)=0:=by
  intro V z J k l alt cross
  let G:=coordTensor H.g p
  let t:=fderiv ℝ J (0:V)
  let n:=originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
  let a:=originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
  have lo:=D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there D.lowerSpatialContinuation (by simp)
  have hi:=D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there D.upperSpatialContinuation (by simp)
  have kl:k= -chartGradient G n z:=lo.2.1
  have ll:l= -chartGradient G a z:=hi.2.1
  obtain ⟨inj,ker⟩:=D.other_end_actual_same_lip_differential_exact_two_conormal_kernel
  obtain ⟨_,_,_,_,_,_,nread,aread⟩:=D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  have screen(v:E):v∈t.toLinearMap.range ↔ chartB G z k v=0 ∧ chartB G z l v=0:=by
    rw [kl,ll]
    have nu:n v= -chartB G z (-chartGradient G n z) v:=nread v
    have au: -a v=chartB G z (-chartGradient G a z) v:=aread v
    constructor
    · intro h
      obtain ⟨hn,ha⟩:=(ker v).mp h
      change n v=0 at hn
      change a v=0 at ha
      exact ⟨by linarith only [nu,hn],by linarith only [au,ha]⟩
    · rintro ⟨hn,ha⟩
      apply (ker v).mpr
      exact ⟨(show n v=0 by linarith only [nu,hn]),(show a v=0 by linarith only [au,ha])⟩
  have sep:chartB G z k l≠0:=by
    rw [kl,ll]
    exact (D.at_its_true_corner_the_two_outward_null_axes_strictly_increase_the_same_actual_height_gap_instead_of_skimming_the_common_intersection future).1.ne
  exact kn_actual_the_same_original_coordinate_Hodge_of_any_true_skew_two_form_with_zero_null_lip_mixed_readings_has_zero_mixed_readings_without_assuming_its_dual_value_or_a_preselected_orthonormal_frame G F z k l s sg
    (actualWritten_lorentz_det_negative H.g H.lorentz p ((extChartAt STModel p).map_source (mem_extChartAt_source p))) (originalCornerTransverseLabelCoefficients D.axis D.unit_axis) t.toLinearMap inj (chartB_symm H.g H.lorentz p z) alt lo.2.2.2.1 hi.2.2.2.1 sep screen cross
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.kn_actual_each_original_selected_corner_chamber_transfers_zero_mixed_components_of_any_actual_spacetime_two_form_to_its_true_native_Hodge_using_the_whole_spacelike_lip_and_both_of_its_own_physical_null_axes
