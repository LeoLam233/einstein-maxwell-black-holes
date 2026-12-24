import TOD6_OTHER_END_ACTUAL_EVERY_SELECTED_ORIGINAL_CORNER_LABEL_RETURNS_ITS_OWN_ACTUAL_ANGULAR_KILLING_FIELD_WHOSE_LIP_PUSHFORWARD_IS_THE_ORIGINAL_STATIONARY_GENERATOR_THROUGHOUT_THE_COMMON_DOUBLE_SHEET
import TOD6_OTHER_END_ACTUAL_A_TRUE_PHYSICAL_IMMERSION_WITH_THE_ACTUAL_TANGENTIAL_KILLING_FIELD_CARRIES_ITS_OWN_SMOOTH_TWO_SIDED_LABEL_FLOW_TO_THE_ORIGINAL_AMBIENT_STATIONARY_FLOW_ON_ONE_COMMON_PRODUCT_NEIGHBORHOOD_R2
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

theorem ClassificationInput.every_genuine_selected_corner_label_has_its_own_jointly_smooth_angular_flow_whose_entire_local_orbits_are_the_actual_stationary_translates_of_the_same_physical_corner_surface
    [MeasurableSpace M] [BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S)) (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hp:l.point∈H.HplusClosed) (hm:l.point∈H.HminusClosed):
    let p:=l.point
    ∃D:H.OriginalOneSideCornerJetBox p, FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      let V:=OriginalCornerTransversePlane D.axis
      let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
      let e:=extChartAt STModel p
      let J:=fun y:V=>e p+D.frame (D.timeActualLip y,D.spatialActualLip y)
      let K:=Tod4.writtenGenerator H.flow p
      let Y:=fun y:V=>(T.symm (D.frame.symm (K (J y))).2).1
      (∀ᶠ y in 𝓝 (0:V),ContDiffAt ℝ ∞ Y y ∧ fderiv ℝ J y (Y y)=K (J y)) ∧
      ∃d>0,∃P:V×ℝ→V,∀y∈ball (0:V) d,P (y,0)=y ∧ ∀t∈Ioo (-d) d,
        ContDiffAt ℝ ∞ P (y,t) ∧ HasDerivAt (fun s:ℝ=>P (y,s)) (Y (P (y,t))) t ∧
        e.symm (J (P (y,t)))=H.flow.eval t (e.symm (J y)):=by
  intro p
  obtain ⟨D,clock,field,_⟩:=H.every_original_selected_double_horizon_label_owns_one_actual_smooth_angular_generator_which_pushes_forward_to_the_original_Killing_field_on_its_very_same_corner_surface l hp hm
  let V:=OriginalCornerTransversePlane D.axis
  let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let e:=extChartAt STModel p
  let J:=fun y:V=>e p+D.frame (D.timeActualLip y,D.spatialActualLip y)
  let K:=Tod4.writtenGenerator H.flow p
  let Y:=fun y:V=>(T.symm (D.frame.symm (K (J y))).2).1
  refine ⟨D,clock,field,?_⟩
  apply H.the_native_flow_of_a_genuine_angular_Killing_field_maps_to_the_original_spacetime_stationary_orbit_not_merely_to_a_curve_with_the_same_initial_velocity p (0:V) J Y
  filter_upwards [field,D.same_box_lip_actual_spatial_time_and_side_near_center,D.other_end_actual_native_near_lip_chart_exact.2] with y h g chart
  exact ⟨h.1,contDiffAt_const.add (D.frame.contDiff.contDiffAt.comp y (g.2.1.prodMk g.1)),chart.1,h.2⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_genuine_selected_corner_label_has_its_own_jointly_smooth_angular_flow_whose_entire_local_orbits_are_the_actual_stationary_translates_of_the_same_physical_corner_surface
