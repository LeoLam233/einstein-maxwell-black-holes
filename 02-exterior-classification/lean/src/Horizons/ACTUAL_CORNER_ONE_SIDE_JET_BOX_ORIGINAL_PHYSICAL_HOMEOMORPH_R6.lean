import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_QUADRANT_CLOSED_READ_R6

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

def sameBoxOriginalWrittenToPhysical (D : H.OriginalOneSideCornerJetBox p) :
    OpenPartialHomeomorph ((OriginalCornerTransversePlane D.axis × ℝ) × ℝ) M :=
  let A := D.sameBoxOriginalSpatialTimeFrame
  let z := extChartAt STModel p p
  let S : Homeomorph SpaceTimeModel SpaceTimeModel :=
    { toFun := fun x => z+x
      invFun := fun x => x-z
      left_inv := by intro x; dsimp; abel
      right_inv := by intro x; dsimp; abel
      continuous_toFun := continuous_const.add continuous_id
      continuous_invFun := continuous_id.sub continuous_const }
  ((A.toHomeomorph.trans S).toOpenPartialHomeomorph).trans (chartAt SpaceTimeModel p).symm

omit [MeasurableSpace M] [BorelSpace M] in
theorem same_box_original_written_to_physical_exact
    (D : H.OriginalOneSideCornerJetBox p)
    (w : (OriginalCornerTransversePlane D.axis × ℝ) × ℝ) :
    D.sameBoxOriginalWrittenToPhysical w =
      (extChartAt STModel p).symm (extChartAt STModel p p+D.sameBoxOriginalSpatialTimeFrame w) := rfl

omit [MeasurableSpace M] [BorelSpace M] in
theorem same_box_original_written_to_physical_zero
    (D : H.OriginalOneSideCornerJetBox p) :
    0 ∈ D.sameBoxOriginalWrittenToPhysical.source ∧ D.sameBoxOriginalWrittenToPhysical 0 = p := by
  have hz : extChartAt STModel p p ∈ (chartAt SpaceTimeModel p).target :=
    (chartAt SpaceTimeModel p).map_source (mem_chart_source SpaceTimeModel p)
  constructor
  · change (0:((OriginalCornerTransversePlane D.axis × ℝ) × ℝ)) ∈ Set.univ ∧
      extChartAt STModel p p+D.sameBoxOriginalSpatialTimeFrame 0 ∈ (chartAt SpaceTimeModel p).target
    exact ⟨mem_univ _,by rwa [map_zero,add_zero]⟩
  · rw [D.same_box_original_written_to_physical_exact,map_zero,add_zero]
    exact (extChartAt STModel p).left_inv (mem_extChartAt_source p)

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_original_written_to_physical_exact
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_original_written_to_physical_zero
