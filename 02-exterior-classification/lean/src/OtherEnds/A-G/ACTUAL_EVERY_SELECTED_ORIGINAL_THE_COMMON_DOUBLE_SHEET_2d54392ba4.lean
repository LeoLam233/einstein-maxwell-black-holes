import TOD6_OTHER_END_ACTUAL_THE_SAME_NATIVE_TWO_NULL_CORNER_HAS_AN_EXPLICIT_PHYSICAL_SCREEN_READER_WHICH_INVERTS_THE_DIFFERENTIAL_OF_ITS_ACTUAL_LIP_ON_THE_COMMON_KERNEL_THROUGHOUT_A_TRUE_OPEN_GERM_R2
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_STATIONARY_GENERATOR_IN_ITS_ACTUAL_MANIFOLD_CHART_IS_SMOOTH_OF_ALL_ORDERS_AT_EVERY_TRUE_CHART_TARGET_EVENT
import TOD6_OTHER_END_ACTUAL_SELECTED_CORNER_TRUE_KILLING_LIP_KERNEL_GERM_R3
import TOD6_OTHER_END_ACTUAL_NATIVE_NEAR_LIP_CHART_EXACT_R3
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_SPACELIKE_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.every_original_selected_double_horizon_label_owns_one_actual_smooth_angular_generator_which_pushes_forward_to_the_original_Killing_field_on_its_very_same_corner_surface
    [MeasurableSpace M] [BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S)) (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hp:l.point∈H.HplusClosed) (hm:l.point∈H.HminusClosed):
    let p:=l.point
    ∃D:H.OriginalOneSideCornerJetBox p, FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      let V:=OriginalCornerTransversePlane D.axis
      let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
      let z:=extChartAt STModel p p
      let J:=fun y:V=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
      let K:=Tod4.writtenGenerator H.flow p
      let Y:=fun y:V=>(T.symm (D.frame.symm (K (J y))).2).1
      (∀ᶠ y in 𝓝 (0:V), ContDiffAt ℝ ∞ Y y ∧ fderiv ℝ J y (Y y)=K (J y)) ∧
      (∀w:V,w≠0 → 0<chartB (coordTensor H.g p) z (fderiv ℝ J 0 w) (fderiv ℝ J 0 w)):=by
  intro p
  obtain ⟨D,fut,rows⟩:=H.other_end_actual_selected_corner_Killing_in_two_original_lip_kernels_on_germ l hp hm
  let V:=OriginalCornerTransversePlane D.axis
  let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let z:=extChartAt STModel p p
  let J:=fun y:V=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
  let K:=Tod4.writtenGenerator H.flow p
  let Y:=fun y:V=>(T.symm (D.frame.symm (K (J y))).2).1
  have chart:=D.other_end_actual_native_near_lip_chart_exact.2
  refine ⟨D,fut,?_,D.same_box_actual_lip_center_is_spacelike⟩
  filter_upwards [chart,D.same_box_lip_actual_spatial_time_and_side_near_center,rows,D.the_actual_jacobian_of_the_selected_corner_lip_reconstructs_every_original_double_tangent_from_its_own_physical_angular_row_throughout_the_same_local_room] with y hJ hS hK hR
  have js:ContDiffAt ℝ ∞ J y:=contDiffAt_const.add (D.frame.contDiff.contDiffAt.comp y (hS.2.1.prodMk hS.1))
  have ks:ContDiffAt ℝ ∞ (K ∘ J) y:=(H.the_original_physical_Killing_vector_written_in_one_genuine_chart_is_smooth_of_all_orders_on_the_whole_chart_target p (J y) hJ.1).comp y js
  have ws:ContDiffAt ℝ ∞ Y y:=(T.symm.contDiff.contDiffAt.comp y (D.frame.symm.contDiff.contDiffAt.comp y ks).snd).fst
  exact ⟨ws,hR (K (J y)) hK.1 hK.2⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_original_selected_double_horizon_label_owns_one_actual_smooth_angular_generator_which_pushes_forward_to_the_original_Killing_field_on_its_very_same_corner_surface
