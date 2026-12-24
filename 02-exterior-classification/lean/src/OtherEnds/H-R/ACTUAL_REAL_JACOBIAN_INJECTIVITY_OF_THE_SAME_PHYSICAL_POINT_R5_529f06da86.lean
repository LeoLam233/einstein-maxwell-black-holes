import TOD6_OTHER_END_ACTUAL_A_GENUINE_LOCAL_C2_TUBE_WRITTEN_IN_ANY_OUTPUT_CHART_IS_C2_IN_ITS_OWN_CENTRAL_PHYSICAL_CHART_AND_ITS_FIRST_JET_THERE_IS_THE_TRUE_INTRINSIC_SPACETIME_DERIVATIVE_R5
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

theorem ClassificationInput.actual_C2_tube_injective_written_jet_in_one_true_chart_has_an_injective_jet_in_its_own_central_chart
    (H:ClassificationInput (M:=M) (S:=S)) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E→M) (x:E) (j:M) (hS:∀ᶠ y in 𝓝 x,F y∈(extChartAt STModel j).source)
    (hD:ContDiffAt ℝ (1+1) ((extChartAt STModel j) ∘ F) x)
    (hI:Injective (fderiv ℝ ((extChartAt STModel j) ∘ F) x)):
    let d:=extChartAt STModel (F x)
    ContDiffAt ℝ (1+1) (d ∘ F) x ∧ Injective (fderiv ℝ (d ∘ F) x):=by
  let e:=extChartAt STModel j
  let p:=F x
  let d:=extChartAt STModel p
  have hp:p∈e.source:=hS.self_of_nhds
  obtain ⟨hc,h0⟩:=H.other_end_actual_any_genuine_C2_output_chart_transfers_to_the_same_true_central_spacetime_chart_with_intrinsic_derivative F x j hS hD
  have mF:MDifferentiableAt 𝓘(ℝ,E) STModel F x:=(H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
    j F x 0 0 hS (hD.differentiableAt (by norm_num))).1
  have md:MDifferentiableAt STModel STModel e p:=mdifferentiableAt_extChartAt (I:=STModel) (x:=j) (by simpa only [e,extChartAt_source] using hp)
  have he(v:E):fderiv ℝ (e ∘ F) x v=chartForward j p (mfderiv 𝓘(ℝ,E) STModel F x v):=by
    rw [←mfderiv_eq_fderiv,mfderiv_comp x md mF]
    rfl
  refine ⟨hc,?_⟩
  intro v w hv
  apply hI
  exact (he v).trans ((congrArg (chartForward j p) (((h0 v).symm.trans hv).trans (h0 w))).trans (he w).symm)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_C2_tube_injective_written_jet_in_one_true_chart_has_an_injective_jet_in_its_own_central_chart
