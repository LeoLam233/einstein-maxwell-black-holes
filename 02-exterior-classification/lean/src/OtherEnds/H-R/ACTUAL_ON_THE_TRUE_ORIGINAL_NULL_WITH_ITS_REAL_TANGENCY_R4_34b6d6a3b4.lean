import TOD6_OTHER_END_ACTUAL_THE_GENUINE_PHYSICAL_GRADIENT_OF_EACH_ACTUAL_CORNER_GRAPH_DEFINING_HEIGHT_IS_EXACTLY_ITS_OWN_RAISED_NULL_CONORMAL_AT_THAT_SAME_GRAPH_EVENT_R4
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_spatial_projection_of_the_actual_raised_sheet_normal_reconstructs_the_whole_original_nonzero_null_vector_by_the_graph_differential
    [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (h:SpaceModel→ℝ) (x:SpaceModel) (hx:DifferentiableAt ℝ h x)
    (target:D.nativeCornerSheetEvent h x∈(extChartAt STModel p).target)
    (null:let p':=D.nativeCornerSheetEvent h x
      let K:=D.nativeCornerSheetNullAxis h x
      chartB (coordTensor H.g p) p' K K=0):
    D.nativeCornerSheetNullAxis h x≠0 ∧
      fderiv ℝ (D.nativeCornerSheetEvent h) x (D.nativeSpatialNullAxis h x)=D.nativeCornerSheetNullAxis h x:=by
  let z:=extChartAt STModel p p
  let y:=D.nativeCornerSheetEvent h x
  let G:=coordTensor H.g p
  let B:=chartB G y
  let K:=D.nativeCornerSheetNullAxis h x
  let n:=originalCornerAmbientConormal D.frame (fderiv ℝ h x)
  let f:=D.nativeCornerSheetHeight h
  have idg:chartGradient G f y= -K:=by change chartGradient G f y= -(-chartGradient G f y);rw [neg_neg]
  have inv:IsUnit (G y).det:=isUnit_iff_ne_zero.mpr (actualWritten_lorentz_det_negative H.g H.lorentz p target).ne
  have df:fderiv ℝ f y=n:=(D.the_actual_native_sheet_field_defined_by_its_own_ambient_graph_height_is_exactly_the_metric_dual_of_that_same_graphs_written_conormal_at_every_smooth_graph_event h x hx).1
  have scalar(v:SpaceTimeModel):n v= -B v K:=by
    have pair:=chartGradient_pair G f y v inv
    rw [df,idg,map_neg] at pair
    exact pair.symm
  have W:= (original_corner_ambient_conormal_reads_physical_columns D.frame (fderiv ℝ h x) 0).1
  have nz:K≠0:=by
    intro zero
    have eq:=scalar (D.frame (1,0))
    rw [zero,map_zero,neg_zero] at eq
    exact one_ne_zero (W.symm.trans eq)
  have ker:n K=0:=(scalar K).trans (by rw [show B K K=0 from null,neg_zero])
  have jr:HasFDerivAt (D.nativeCornerSheetEvent h) (D.frame.toContinuousLinearMap.comp ((fderiv ℝ h x).prod (ContinuousLinearMap.id ℝ SpaceModel))) x:=
    (D.frame.toContinuousLinearMap.hasFDerivAt.comp x (hx.hasFDerivAt.prodMk (hasFDerivAt_id x))).const_add z
  have eq:(D.frame.symm K).1=fderiv ℝ h x (D.frame.symm K).2:=by
    change (D.frame.symm K).1-fderiv ℝ h x (D.frame.symm K).2=0 at ker
    exact sub_eq_zero.mp ker
  refine ⟨nz,?_⟩
  rw [jr.fderiv]
  change D.frame (fderiv ℝ h x (D.frame.symm K).2,(D.frame.symm K).2)=K
  have whole:(fderiv ℝ h x (D.frame.symm K).2,(D.frame.symm K).2)=D.frame.symm K:=Prod.ext eq.symm rfl
  exact (congrArg D.frame whole).trans (D.frame.apply_symm_apply K)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_spatial_projection_of_the_actual_raised_sheet_normal_reconstructs_the_whole_original_nonzero_null_vector_by_the_graph_differential
