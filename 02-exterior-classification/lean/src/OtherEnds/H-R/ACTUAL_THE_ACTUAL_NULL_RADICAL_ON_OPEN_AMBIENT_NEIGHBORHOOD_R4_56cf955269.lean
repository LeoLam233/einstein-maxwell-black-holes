import TOD6_OTHER_END_ACTUAL_ON_THE_WHOLE_ACTUAL_SMOOTH_HORIZON_GRAPH_NEAR_A_VISIBLE_ORIGINAL_EVENT_EVERY_NATIVE_NULL_TANGENT_IS_A_MULTIPLE_OF_THE_TRUE_METRIC_GRADIENT_OF_ITS_OWN_DEFINING_HEIGHT
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_SMOOTH_HEIGHT_IN_THE_ACTUAL_FOUR_DIMENSIONAL_CHART_CUTS_OUT_THE_PHYSICAL_HORIZON_EXACTLY_AND_ITS_OWN_GRADIENT_ANNIHILATES_IT_ON_THE_WHOLE_SHEET_GERM_R3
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

theorem ClassificationInput.ActualHorizonGraphBox.every_null_tangent_to_the_true_height_zero_surface_is_pointwise_collinear_with_its_own_radical_in_an_ambient_open_germ
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M}
    (D:H.ActualHorizonGraphBox p V) (rig:D.OriginalSmoothPhysicalHorizon):
    let z:=extChartAt STModel p p
    let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
    let f:=horizonActualGraphDefining D.b
    ∀ᶠ y:SpaceTimeModel in 𝓝 0, f y=0 → ∀v:SpaceTimeModel,
      fderiv ℝ f y v=0 → chartB G y v v=0 → ∃a:ℝ,v=a • chartGradient G f y:=by
  let J:=fluxBoxFrame 1 (by norm_num)
  let f:=horizonActualGraphDefining D.b
  let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
  let proj:=nullAreaGraphProjection
  have z:proj (0:SpaceTimeModel)=0:=proj.map_zero
  have htend:Tendsto proj (𝓝 0) (𝓝 0):=z ▸ proj.continuous.continuousAt.tendsto
  have near:=D.every_null_tangent_to_the_actual_original_graph_is_pointwise_a_multiple_of_its_native_metric_gradient_on_one_open_sheet_patch rig
  filter_upwards [htend.eventually near] with y h
  intro hzero v tangent null
  have eq:y 0=D.b (proj y):=sub_eq_zero.mp hzero
  have pt:J (D.b (proj y),proj y)=y:=(congrArg (fun t:ℝ=>J (t,proj y)) eq.symm).trans (nullAreaSpaceTime_vertical_base y)
  change ∀v:SpaceTimeModel,fderiv ℝ f (J (D.b (proj y),proj y)) v=0 →
    chartB G (J (D.b (proj y),proj y)) v v=0 → ∃a:ℝ,v=a • chartGradient G f (J (D.b (proj y),proj y)) at h
  rw [pt] at h
  exact h v tangent null
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.every_null_tangent_to_the_true_height_zero_surface_is_pointwise_collinear_with_its_own_radical_in_an_ambient_open_germ
