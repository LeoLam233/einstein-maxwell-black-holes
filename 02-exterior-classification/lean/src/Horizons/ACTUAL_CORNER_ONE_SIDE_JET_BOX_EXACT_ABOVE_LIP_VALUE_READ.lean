import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_TRACE_GERMS_R6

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
theorem same_box_both_continuations_read_original_above_exact_lip
    (D : H.OriginalOneSideCornerJetBox p) (y : OriginalCornerTransversePlane D.axis)
    (hy : (y:SpaceModel) ∈ ball (0:SpaceModel) D.v) (t : ℝ)
    (ht : ((y:SpaceModel),t) ∈ D.room) (hl : D.lip (y:SpaceModel) < t) (hu : t < D.top) :
    let x := (y:SpaceModel)+t • D.axis
    D.upperSpatialContinuation x = D.bPlus x ∧ D.lowerSpatialContinuation x = D.bMinus x := by
  dsimp only
  let x := (y:SpaceModel)+t • D.axis
  let R := originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  have hR : R x = ((y:SpaceModel),t) :=
    original_corner_vertical_true_right_inverse_at_original_axis_split D.axis D.unit_axis y t
  have hW : x ∈ D.physicalSpatialJetWindow := by
    change R x ∈ D.room ∩ originalWedgeEpigraph D.lip (ball (0:SpaceModel) D.v) D.top
    rw [hR]
    exact ⟨ht,hy,hl,hu⟩
  have h := D.physical_spatial_jet_window_matches_both_original_jets x hW
  have hA := original_corner_vertical_true_right_inverse_reads_same_spatial D.axis D.unit_axis x
  constructor
  · change (D.jp (R x)).1 = D.bPlus x
    rw [h.1.2]
    exact congrArg D.bPlus hA
  · change (D.jq (R x)).1 = D.bMinus x
    rw [h.2.2]
    exact congrArg D.bMinus hA

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_both_continuations_read_original_above_exact_lip
