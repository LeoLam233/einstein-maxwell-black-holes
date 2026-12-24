import TOD6_OTHER_END_ACTUAL_A_TRUE_SPACETIME_DEFINING_FUNCTION_OF_A_FINITE_S1_FACE_PAYS_THE_ORIENTED_NULL_JET_IN_THE_SELECTED_NATIVE_CORNER_CHART_REGARDLESS_OF_THE_SMOOTHING_CHART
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_actual_smoothed_finite_face_defined_in_its_own_original_temporal_chart_drives_both_true_corner_clock_roots_without_recentering_that_chart
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (ft:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))
    (m:M)(ps:p∈(extChartAt STModel m).source)
    (F:OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel) (h:SpaceModel→ℝ):
    let e:=extChartAt STModel m;let x:=e p;let q:=F.symm x;let z:=extChartAt STModel p p
    x∈F.target→q.1=h q.2→ContDiffAt ℝ ∞ F.symm x→ContDiffAt ℝ ∞ h q.2→
    ∀c>0,(∀v:SpaceTimeModel,‖v‖=1→chartB (coordTensor H.g m) x v v≤0→chartB (coordTensor H.g m) x v (writtenTime H.timeDirection m x)≤0→
      let a:=fderiv ℝ F.symm x v;c≤a.1-fderiv ℝ h q.2 a.2)→
    let K:Set M:={y|∃u:SpaceModel,(h u,u)∈F.source ∧ F (h u,u)=e y}
    ∃θ:SpaceTimeModel→ℝ,θ z=0 ∧ ContDiffAt ℝ ∞ θ z ∧
      fderiv ℝ θ z (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0)=1 ∧
      fderiv ℝ θ z (-D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0)<0 ∧
      (∀w:SpaceTimeModel,w≠0→fderiv ℝ θ z w=0→0<chartB (coordTensor H.g p) z w w) ∧
      ∀ᶠ w in 𝓝 z,θ w=0↔(extChartAt STModel p).symm w∈K:=by
  intro e x q z tx edge fC hC c cp cone K
  obtain ⟨ρ,sm,rz,graph,_,sp⟩:=H.actualS1_the_same_native_smooth_graph_at_its_real_finite_face_pays_a_true_ambient_defining_function_and_null_sign p m ps F h tx edge fC hC c cp cone
  exact D.the_original_ambient_spacelike_defining_function_produced_in_any_S1_temporal_room_can_be_read_in_the_selected_corner_chart_and_normalized_on_its_two_actual_null_axes ft K ρ sm rz graph sp
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_actual_smoothed_finite_face_defined_in_its_own_original_temporal_chart_drives_both_true_corner_clock_roots_without_recentering_that_chart
