import TOD6_OTHER_END_ACTUAL_ONE_TRUE_SELECTED_CORNER_HORIZON_FOOT_CHART_WITH_ITS_OWN_LOCAL_READOUT_CLOSED_CLOCK_RADICAL_AND_POSITIVE_PHYSICAL_ANGULAR_METRIC_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.the_angular_foot_reader_on_its_own_common_lip_returns_the_actual_original_angle_and_exact_zero_clock
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} {D:H.OriginalOneSideCornerJetBox p} {b:Bool} {side:Set M}
    (C:D.ActualPhysicalFootChart b side):
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),C.read (D.actualAngularLipImmersion y)=(y,0):=by
  let X:=OriginalCornerTransversePlane D.axis
  have t:Tendsto (fun y:X=>(y,(0:ℝ))) (𝓝 (0:X)) (𝓝 (0:X×ℝ)):=(continuous_id.prodMk continuous_const).tendsto (0:X)
  filter_upwards [C.lip,t.eventually C.read_flow] with y eq hit
  rw [←eq];exact hit
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.the_angular_foot_reader_on_its_own_common_lip_returns_the_actual_original_angle_and_exact_zero_clock
