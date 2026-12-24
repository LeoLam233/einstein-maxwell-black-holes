import TOD6_HORIZON_ACTUAL_CORNER_SIGNED_CONTINUATIONS_EXACT_SELECTED_SIDE
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_BOTH_CONTINUATIONS_SMOOTH_GERM
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

omit [MeasurableSpace M] [BorelSpace M] in
theorem actual_corner_same_box_written_inverse_affine_exact
    (D : H.OriginalOneSideCornerJetBox p) (q : M) :
    D.sameBoxOriginalWrittenToPhysical.symm q =
      D.sameBoxOriginalSpatialTimeFrame.symm (extChartAt STModel p q-extChartAt STModel p p) := rfl

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actual_corner_same_box_written_inverse_affine_exact