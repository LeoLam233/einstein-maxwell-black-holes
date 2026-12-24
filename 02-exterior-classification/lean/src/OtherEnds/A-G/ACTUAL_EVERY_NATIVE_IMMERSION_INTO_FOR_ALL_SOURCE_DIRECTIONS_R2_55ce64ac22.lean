import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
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

theorem ClassificationInput.ActualHorizonGraphBox.the_native_graph_box_reading_of_any_real_spacetime_section_has_exactly_its_physical_metric_in_all_tangent_slots
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V)
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B:E→M) (x:E) (bd:MDifferentiableAt 𝓘(ℝ,E) STModel B x) (bx:B x∈(extChartAt STModel p).source):
    let e:=extChartAt STModel p
    let j:=fun y:E=>D.L.symm (e (B y)-e p)
    let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
    ∀u v:E,immersionMetric G j x u v=H.g (B x) (mfderiv 𝓘(ℝ,E) STModel B x u) (mfderiv 𝓘(ℝ,E) STModel B x v):=by
  let e:=extChartAt STModel p
  let W:=e ∘ B
  let j:=fun y:E=>D.L.symm (W y-e p)
  let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
  have hS:∀ᶠ y in 𝓝 x,B y∈e.source:=bd.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds bx)
  have de:MDifferentiableAt STModel STModel e (B x):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [extChartAt_source] using bx)
  have dw:DifferentiableAt ℝ W x:=mdifferentiableAt_iff_differentiableAt.mp (de.comp x bd)
  have dj:HasFDerivAt j (D.L.symm.toContinuousLinearMap.comp (fderiv ℝ W x)) x:=D.L.symm.toContinuousLinearMap.hasFDerivAt.comp x (dw.hasFDerivAt.sub_const (e p))
  have pt:e p+D.L (j x)=W x:=by change e p+D.L (D.L.symm (W x-e p))=W x;rw [D.L.apply_symm_apply];abel
  have row(u:E):D.L (fderiv ℝ j x u)=fderiv ℝ W x u:=by
    rw [dj.fderiv];exact D.L.apply_symm_apply _
  change ∀u v:E,immersionMetric G j x u v=H.g (B x) (mfderiv 𝓘(ℝ,E) STModel B x u) (mfderiv 𝓘(ℝ,E) STModel B x v)
  intro u v
  have q:= (H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives p B x u v hS dw).2
  change chartB G (j x) (fderiv ℝ j x u) (fderiv ℝ j x v)=_
  rw [show G=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L from rfl,nullFluxBoxMetric_bilinear,pt,row u,row v]
  exact q
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_native_graph_box_reading_of_any_real_spacetime_section_has_exactly_its_physical_metric_in_all_tangent_slots
