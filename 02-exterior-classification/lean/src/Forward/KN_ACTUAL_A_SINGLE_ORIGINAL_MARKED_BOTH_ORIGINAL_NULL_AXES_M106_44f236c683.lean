import TOD2_FORWARD_KN_ACTUAL_THE_SAME_ORIGINAL_FARADAY_FORM_HAS_NO_MIXED_SLOT_BETWEEN_EITHER_PHYSICAL_NULL_AXIS_AND_THE_COMMON_TWO_DIMENSIONAL_LIP_AT_EVERY_GIVEN_GENUINE_CORNER_M106
import TOD6_OTHER_END_ACTUAL_SAME_SELECTED_CORNER_SIGNS_AND_KILLING_KERNELS
import TOD6_OTHER_END_ACTUAL_KILLING_FORM_NO_MIXED_ON_SUPPLIED_LIP
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_SPACELIKE_R5
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_TRUE_NULL_AXES_AND_THE_WHOLE_REAL_TANGENT_PLANE_OF_EACH_SELECTED_BIFURCATING_ROOM_PAY_THE_HODGE_MIXED_ROW_FROM_THE_ORIGINAL_TWO_FORM_ITSELF_M101
open Set Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel

theorem ClassificationInput.kn_actual_the_same_original_labeled_bifurcating_face_has_a_single_genuine_spacelike_tangent_plane_on_which_both_normal_axes_have_zero_mixed_component_in_each_of_F_starF_dK_and_stardK_of_the_original_stationary_solution
    (H:ClassificationInput (M:=M) (S:=S))
    (a:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hP:a.point∈H.HplusClosed) (hM:a.point∈H.HminusClosed):
    let p:=a.point
    ∃(D:H.OriginalOneSideCornerJetBox p) (side:Set M),IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ a.germ=𝓝[side] p ∧
    let Y:=OriginalCornerTransversePlane D.axis
    let z:=extChartAt STModel p p
    let J:=fun y:Y=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let K:=actualExteriorOne (fun y=>H.g y (H.T y))
    let G:=coordTensor H.g p
    writtenGenerator H.flow p z∈(fderiv ℝ J 0).range ∧
    FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      (∀u:Y,u≠0→0<chartB G z (fderiv ℝ J 0 u) (fderiv ℝ J 0 u)) ∧
      ∀s:ℝ,s=1 ∨ s= -1 →
      ∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),∀u:Y,
        let n:=D.nativeCornerSheetNullAxis h 0
        let v:=fderiv ℝ J 0 u
        chartB (coordTensor H.F p) z n v=0 ∧ chartB (writtenFixedHodge G (coordTensor H.F p) s) z n v=0 ∧
        chartB (coordTensor K p) z n v=0 ∧ chartB (writtenFixedHodge G (coordTensor K p) s) z n v=0:=by
  intro p
  obtain ⟨D,future,side,f,g,os,ps,hs,germ,_,_,_,_,_,_,_,hKT⟩:=H.other_end_actual_same_selected_corner_signs_and_Killing_lip_kernels a hP hM
  let Q:=H.arbitraryOriginalKIDEnd H.selectedEnd
  have original:=Q.other_end_actual_Killing_form_no_mixed_on_supplied_same_lip p D hKT
  refine ⟨D,side,os,ps,hs,germ,?_⟩
  intro Y z J K G
  have zeroJ:J 0=z:=by
    have thi:D.timeActualLip (0:Y)=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
    change z+D.frame (D.timeActualLip 0,D.spatialActualLip 0)=z
    rw [thi,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero]
  have base:=hKT.self_of_nhds
  change originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip 0)) (writtenGenerator H.flow p (J 0))=0 ∧
    originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip 0)) (writtenGenerator H.flow p (J 0))=0 at base
  rw [zeroJ,D.spatialActualLip_zero] at base
  have kt:=((D.other_end_actual_same_lip_differential_exact_two_conormal_kernel).2 (writtenGenerator H.flow p z)).mpr base
  refine ⟨kt,future,D.same_box_actual_lip_center_is_spacelike,?_⟩
  have mix(h:SpaceModel→ℝ) (hw:h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ))) (u:Y):
      chartB (coordTensor K p) z (fderiv ℝ J 0 u) (D.nativeCornerSheetNullAxis h 0)=0:=by
    have idaxis:=D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there h hw
    rw [idaxis.2.1,chartB_read_at_source K p p (mem_extChartAt_source p)]
    rcases Set.mem_insert_iff.mp hw with upper|lower
    · rw [upper];exact (original u).2
    · rw [Set.mem_singleton_iff.mp lower];exact (original u).1
  intro s sg
  have alt(n v:E):chartB (coordTensor K p) z n v= -chartB (coordTensor K p) z v n:=by
    rw [chartB_read_at_source K p p (mem_extChartAt_source p),chartB_read_at_source K p p (mem_extChartAt_source p)]
    change actualExteriorOne _ p _ _= -actualExteriorOne _ p _ _
    rw [actualExteriorOne_eval,actualExteriorOne_eval]
    simp only [exteriorOneAt,sub_apply,ContinuousLinearMap.flip_apply]
    ring
  have primary(h:SpaceModel→ℝ) (hw:h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ))) (u:Y):
      chartB (coordTensor K p) z (D.nativeCornerSheetNullAxis h 0) (fderiv ℝ J 0 u)=0:=by
    rw [alt,mix h hw u,neg_zero]
  have dual:=D.kn_actual_each_original_selected_corner_chamber_transfers_zero_mixed_components_of_any_actual_spacetime_two_form_to_its_true_native_Hodge_using_the_whole_spacelike_lip_and_both_of_its_own_physical_null_axes future (coordTensor K p) s sg alt
    (fun u=>⟨primary _ (by simp) u,primary _ (by simp) u⟩)
  intro h hw u n v
  have em:=D.kn_actual_the_Faraday_form_of_the_original_classification_input_has_both_zero_mixed_rows_in_the_two_physical_null_axes_and_every_tangent_of_the_identical_actual_selected_bifurcation_face
  refine ⟨em false s h hw u,em true s h hw u,primary h hw u,?_⟩
  rcases Set.mem_insert_iff.mp hw with high|low
  · change chartB _ z (D.nativeCornerSheetNullAxis h 0) (fderiv ℝ J 0 u)=0;rw [high];exact (dual u).2
  · change chartB _ z (D.nativeCornerSheetNullAxis h 0) (fderiv ℝ J 0 u)=0;rw [Set.mem_singleton_iff.mp low];exact (dual u).1
end
end EMClassification
#print axioms EMClassification.ClassificationInput.kn_actual_the_same_original_labeled_bifurcating_face_has_a_single_genuine_spacelike_tangent_plane_on_which_both_normal_axes_have_zero_mixed_component_in_each_of_F_starF_dK_and_stardK_of_the_original_stationary_solution
