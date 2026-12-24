import TOD6_OTHER_END_ACTUAL_EACH_OF_THE_TWO_TRUE_NULL_FACES_AT_A_SELECTED_DOUBLE_HORIZON_EDGE_HAS_ONE_SMOOTH_SPACETIME_FLOW_CHART_AND_A_LEFT_INVERSE_READING_BOTH_THE_ACTUAL_CORNER_LABEL_AND_THE_EXACT_PHYSICAL_CLOCK_R5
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

structure ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (upper:Bool) (side:Set M) where
  flow : OriginalCornerTransversePlane D.axis × ℝ → M
  read : M → OriginalCornerTransversePlane D.axis × ℝ
  flow_zero : flow 0=p
  read_zero : read p=0
  flow_smooth : ∀ᶠ b in 𝓝 0,ContMDiffAt 𝓘(ℝ,OriginalCornerTransversePlane D.axis×ℝ) STModel ∞ flow b
  read_smooth : ∀ᶠ q in 𝓝 p,ContMDiffAt STModel 𝓘(ℝ,OriginalCornerTransversePlane D.axis×ℝ) ∞ read q
  read_flow : ∀ᶠ b in 𝓝 0,read (flow b)=b
  flow_read : ∀ᶠ q in 𝓝 p,q∈closure side→q∈(if upper then H.HplusClosed else H.HminusClosed)→flow (read q)=q ∧ 0≤(read q).2
  lip : ∀ᶠ y in 𝓝 0,flow (y,0)=D.actualAngularLipImmersion y
  side_face : ∀ᶠ b in 𝓝 0,0<b.2→flow b∈closure side ∧ flow b∈(if upper then H.HplusClosed else H.HminusClosed)
  width : ℝ
  positive_width : 0<width
  true_metric : ∀y∈ball (0:OriginalCornerTransversePlane D.axis) width,∀t∈Icc 0 width,
    let L:=mfderiv 𝓘(ℝ,OriginalCornerTransversePlane D.axis×ℝ) STModel flow (y,t)
    (∀w:OriginalCornerTransversePlane D.axis×ℝ,H.g (flow (y,t)) (L (0,1)) (L w)=0) ∧
    (∀u v:OriginalCornerTransversePlane D.axis,H.g (flow (y,t)) (L (u,0)) (L (v,0))=D.actualAngularLipMetric y u v) ∧
    ∀u:OriginalCornerTransversePlane D.axis,u≠0→0<H.g (flow (y,t)) (L (u,0)) (L (u,0))
theorem ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.read_center
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} {D:H.OriginalOneSideCornerJetBox p} {b:Bool} {side:Set M}
    (C:D.ActualPhysicalFootChart b side):C.read (C.flow 0)=0:=by rw [C.flow_zero,C.read_zero]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.read_center
