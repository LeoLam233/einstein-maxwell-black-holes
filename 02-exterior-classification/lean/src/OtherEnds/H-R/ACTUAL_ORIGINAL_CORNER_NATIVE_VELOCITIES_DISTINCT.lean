import TOD6_OTHER_END_ACTUAL_SAME_CORNER_NORMALIZED_DIRECTIONS_DISTINCT
import TOD6_OTHER_END_ACTUAL_CORNER_REAL_CONTINUED_HEIGHTS_SIGNED_NULL_DUALS_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput

/-- Read strict separation of the two original normalized spatial
directions using the *actual* center physical time column and the
strict vertical gap of the same continued original heights. -/
theorem other_end_actual_same_corner_original_cut_velocities_ne
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x v w : SpaceModel) (a b : ℝ) (D : H.OriginalOneSideCornerJetBox (E.ι x)) :
    let p := E.ι x
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    let J := mfderiv CutModel STModel E.ι x
    let n := E.normal x
    let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    chartBackward p p (-chartGradient G qNeg z) = a • (n+J v) →
    chartBackward p p (-chartGradient G qPos z) = b • (n+J w) → v ≠ w := by
  intro p z G J n qNeg qPos hk hl
  obtain ⟨⟨_,hP⟩,⟨_,hQ⟩⟩ := D.same_box_center_continuations_have_original_first_jet
  have hENeg : qNeg = D.lowerLipCovector := by change originalCornerAmbientConormal D.frame _ = _; rw [hQ]; rfl
  have hEPos : qPos = D.upperLipCovector := by change originalCornerAmbientConormal D.frame _ = _; rw [hP]; rfl
  obtain ⟨hTPos,hTNeg,hGap,_,_⟩ := D.same_box_center_actual_normal_data
  obtain ⟨_,_,_,_,_,_,hNeg,hPos⟩ := D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  have hp : p ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  let J' := ((chartForward p p).comp J).toLinearMap
  let n' := chartForward p p n
  have hK : -chartGradient G qNeg z = a • (n'+J' v) := by
    have h := congrArg (chartForward p p) hk
    rw [chartForward_backward p p hp,map_smul,map_add] at h
    exact h
  have hL : -chartGradient G qPos z = b • (n'+J' w) := by
    have h := congrArg (chartForward p p) hl
    rw [chartForward_backward p p hp,map_smul,map_add] at h
    exact h
  apply other_end_actual_same_corner_spatial_directions_are_distinct
    (chartB G z) n' J' qNeg qPos (D.frame (1,0)) (D.frame (0,D.axis))
    (-chartGradient G qNeg z) (-chartGradient G qPos z) hNeg
    (fun u => by have h := hPos u; rw [neg_apply] at h; linarith only [h])
    (by rw [hENeg]; exact hTNeg) (by rw [hEPos]; exact hTPos)
    (by rw [hENeg,hEPos]; exact hGap) v w a b hK hL

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_corner_original_cut_velocities_ne