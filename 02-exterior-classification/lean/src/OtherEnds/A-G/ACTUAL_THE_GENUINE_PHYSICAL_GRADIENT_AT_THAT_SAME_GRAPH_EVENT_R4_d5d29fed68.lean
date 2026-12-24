import TOD6_OTHER_END_ACTUAL_THE_TWO_ORIGINAL_CONTINUED_CORNER_HEIGHTS_HAVE_SMOOTH_PHYSICAL_SPATIAL_GENERATOR_FIELDS_OF_BOTH_NULL_GRADIENTS_THROUGHOUT_A_SINGLE_OPEN_AMBIENT_ROOM_R3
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_actual_native_sheet_field_defined_by_its_own_ambient_graph_height_is_exactly_the_metric_dual_of_that_same_graphs_written_conormal_at_every_smooth_graph_event
    [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (h:SpaceModel→ℝ) (x:SpaceModel) (hx:DifferentiableAt ℝ h x):
    let z:=D.nativeCornerSheetEvent h x
    let Q:=originalCornerAmbientConormal D.frame (fderiv ℝ h x)
    fderiv ℝ (D.nativeCornerSheetHeight h) z=Q ∧
      D.nativeCornerSheetNullAxis h x= -chartGradient (coordTensor H.g p) Q z:=by
  intro z Q
  let p0:=extChartAt STModel p p
  have point:D.frame.symm (z-p0)=(h x,x):=by
    change D.frame.symm ((p0+D.frame (h x,x))-p0)=(h x,x)
    rw [add_sub_cancel_left,D.frame.symm_apply_apply]
  have hx':DifferentiableAt ℝ h (D.frame.symm (z-p0)).2:=by rw [point];exact hx
  have a:= (original_corner_written_height_inequalities_exact_ambient_conormals D.frame p0 z h hx').1
  have df:fderiv ℝ (D.nativeCornerSheetHeight h) z=Q:=by
    have r:=a.fderiv
    change fderiv ℝ (D.nativeCornerSheetHeight h) z=originalCornerAmbientConormal D.frame (fderiv ℝ h (D.frame.symm (z-p0)).2) at r
    rw [point] at r
    exact r
  refine ⟨df,?_⟩
  change -chartGradient (coordTensor H.g p) (D.nativeCornerSheetHeight h) z= -chartGradient (coordTensor H.g p) Q z
  apply congrArg Neg.neg
  unfold chartGradient chartPartial
  rw [df,Q.hasFDerivAt.fderiv]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_actual_native_sheet_field_defined_by_its_own_ambient_graph_height_is_exactly_the_metric_dual_of_that_same_graphs_written_conormal_at_every_smooth_graph_event
