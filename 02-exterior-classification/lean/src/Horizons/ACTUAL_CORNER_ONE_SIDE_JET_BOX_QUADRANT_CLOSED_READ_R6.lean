import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_QUADRANT_OPEN_READ_R9
import TOD6_HORIZON_ACTUAL_CORNER_CLOSE_SELECTED_SIDE_PHYSICAL_WINDOW_R3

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

def sameBoxOriginalSpatialTimeFrame (D : H.OriginalOneSideCornerJetBox p) :
    ((OriginalCornerTransversePlane D.axis × ℝ) × ℝ) ≃L[ℝ] SpaceTimeModel :=
  ((ContinuousLinearEquiv.prodComm ℝ (OriginalCornerTransversePlane D.axis × ℝ) ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (originalCornerTransverseContinuousFrame D.axis D.unit_axis))).trans D.frame

omit [MeasurableSpace M] [BorelSpace M] in
theorem same_box_original_spatial_time_frame_reads_coordinates
    (D : H.OriginalOneSideCornerJetBox p) (w : (OriginalCornerTransversePlane D.axis × ℝ) × ℝ) :
    D.sameBoxOriginalSpatialTimeFrame w =
      D.frame (w.2,(w.1.1:SpaceModel)+w.1.2 • D.axis) := rfl

/-- At the physical corner, close only the selected branch in the
same original written chart; the unselected branch is never included. -/
theorem same_box_quadrant_closed_reads_selected_original_D
    (D : H.OriginalOneSideCornerJetBox p) :
    let V := OriginalCornerTransversePlane D.axis
    let Φ := fun w : (V × ℝ) × ℝ =>
      (extChartAt STModel p).symm (extChartAt STModel p p+D.sameBoxOriginalSpatialTimeFrame w)
    let side := {w : (V × ℝ) × ℝ | D.lip (w.1.1:SpaceModel) < w.1.2 ∧ Φ w ∈ H.outside}
    ∃ E : OpenPartialHomeomorph ((V × ℝ) × ℝ) (V × (ℝ × ℝ)),
      ∃ W : Set ((V × ℝ) × ℝ),
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ E.source ∧ E 0 = 0 ∧ ContDiffAt ℝ ∞ E.symm (E 0) ∧
        (∀ w ∈ W, w ∈ side ↔ E w ∈ originalCornerPositiveQuadrant) ∧
        ∀ w ∈ W, w ∈ closure (side∩W) ↔ E w ∈ originalCornerClosedQuadrant := by
  dsimp only
  obtain ⟨E,W,hW,h0,hS,hE0,hInv,hRead⟩ := D.same_box_quadrant_open_sign_reads_selected_original_D
  let side := {w : (OriginalCornerTransversePlane D.axis × ℝ) × ℝ |
    D.lip (w.1.1:SpaceModel) < w.1.2 ∧
      (extChartAt STModel p).symm (extChartAt STModel p p+D.sameBoxOriginalSpatialTimeFrame w) ∈ H.outside}
  have hWV : ∀ w ∈ W, w ∈ side ↔ E w ∈ originalCornerPositiveQuadrant :=
    fun x hx => (hRead x hx).symm
  exact ⟨E,W,hW,h0,hS,hE0,hInv,hWV,
    original_corner_close_selected_side_inside_same_physical_window E W side hW hWV hS⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_original_spatial_time_frame_reads_coordinates
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_quadrant_closed_reads_selected_original_D
