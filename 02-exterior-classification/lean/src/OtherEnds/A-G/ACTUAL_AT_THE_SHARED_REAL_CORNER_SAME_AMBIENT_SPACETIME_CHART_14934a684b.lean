import TOD6_OTHER_END_ACTUAL_ON_THE_TRUE_ORIGINAL_NULL_GRAPH_THE_SPATIAL_PROJECTION_OF_ITS_RAISED_HEIGHT_GRADIENT_RECONSTRUCTS_THE_WHOLE_NONZERO_AMBIENT_GENERATOR_WITH_ITS_REAL_TANGENCY_R4
import TOD6_OTHER_END_ACTUAL_BOTH_ACTUAL_SPATIAL_NULL_AXES_HAVE_POSITIVE_FIRST_DERIVATIVE_OF_THE_SAME_CORNER_GAP_AT_THE_ORIGINAL_INTERSECTION_AND_A_COMMON_SMOOTH_FIELD_GERM_R3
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p):
    let e:=extChartAt STModel p
    let z:=e p
    let G:=coordTensor H.g p
    ∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),
      let N:=originalCornerAmbientConormal D.frame (fderiv ℝ h 0)
      let K:=D.nativeCornerSheetNullAxis h 0
      D.nativeCornerSheetEvent h 0=z ∧ K= -chartGradient G N z ∧ K≠0 ∧ chartB G z K K=0 ∧
        fderiv ℝ (D.nativeCornerSheetEvent h) 0 (D.nativeSpatialNullAxis h 0)=K:=by
  intro e z G h chosen
  let N:=originalCornerAmbientConormal D.frame (fderiv ℝ h 0)
  let K:=D.nativeCornerSheetNullAxis h 0
  have geo:=D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ.self_of_nhds h chosen
  have dh:=geo.1.differentiableAt (by simp)
  have pair:=D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have t0:D.timeActualLip 0=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
  have hh:h 0=0:=by
    rcases Set.mem_insert_iff.mp chosen with h1|h1
    · rw [h1];simpa only [D.spatialActualLip_zero,t0] using pair.1.symm
    · rw [Set.mem_singleton_iff.mp h1];simpa only [D.spatialActualLip_zero,t0] using pair.2.symm
  have base:D.nativeCornerSheetEvent h 0=z:=by change z+D.frame (h 0,0)=z;rw [hh,←Prod.zero_eq_mk,map_zero,add_zero]
  have grad:K= -chartGradient G N z:=(D.the_actual_native_sheet_field_defined_by_its_own_ambient_graph_height_is_exactly_the_metric_dual_of_that_same_graphs_written_conormal_at_every_smooth_graph_event h 0 dh).2.trans (congrArg (fun v=> -chartGradient G N v) base)
  obtain ⟨_,_,lower,upper,_,_,_,_⟩:=D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  have iso:chartB G z K K=0:=by
    rw [grad]
    rcases Set.mem_insert_iff.mp chosen with eq|eq
    · change chartB G z (-chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ h 0)) z) (-chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ h 0)) z)=0
      rw [eq];exact upper
    · change chartB G z (-chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ h 0)) z) (-chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ h 0)) z)=0
      rw [Set.mem_singleton_iff.mp eq];exact lower
  have center:z∈e.target:=e.map_source (mem_extChartAt_source p)
  have target:D.nativeCornerSheetEvent h 0∈e.target:=by rw [base];exact center
  have nn:chartB G (D.nativeCornerSheetEvent h 0) K K=0:=by rw [base];exact iso
  obtain ⟨non,tan⟩:=D.the_spatial_projection_of_the_actual_raised_sheet_normal_reconstructs_the_whole_original_nonzero_null_vector_by_the_graph_differential h 0 dh target nn
  exact ⟨base,grad,non,iso,tan⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there
