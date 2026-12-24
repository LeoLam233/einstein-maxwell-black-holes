import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CENTER_NULL_NORMALS_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3
import TOD6_OTHER_END_ACTUAL_CORNER_RAISED_CONORMALS_EXACT_LOWERING_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- The two actual continued height derivatives at the old lip give its
two exact null metric duals. Lower and upper exterior signs are read
against the same old physical time column. -/
theorem actual_corner_continued_height_covectors_are_its_two_signed_null_duals
    (D : H.OriginalOneSideCornerJetBox p) :
    let G := coordTensor H.g p
    let z := extChartAt STModel p p
    let W := fun _ : SpaceTimeModel => D.frame (1,0)
    let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    let kNeg := -chartGradient G qNeg z
    let kPos := -chartGradient G qPos z
    kNeg ≠ 0 ∧ kPos ≠ 0 ∧ chartB G z kNeg kNeg = 0 ∧ chartB G z kPos kPos = 0 ∧
      ChartCausal G W z kNeg ∧ ChartCausal G W z kPos ∧
      (∀ u, qNeg u = -chartB G z kNeg u) ∧ (∀ u, (-qPos) u = chartB G z kPos u) := by
  intro G z W qNeg qPos kNeg kPos
  obtain ⟨⟨_,hP⟩,⟨_,hQ⟩⟩ := D.same_box_center_continuations_have_original_first_jet
  have hENeg : qNeg = D.lowerLipCovector := by change originalCornerAmbientConormal D.frame _ = _; rw [hQ]; rfl
  have hEPos : qPos = D.upperLipCovector := by change originalCornerAmbientConormal D.frame _ = _; rw [hP]; rfl
  obtain ⟨hTPos,hTNeg,_,hNPos,hNNeg⟩ := D.same_box_center_actual_normal_data
  have hz : z ∈ (extChartAt STModel p).target := (extChartAt STModel p).map_source (mem_extChartAt_source p)
  have hDet : IsUnit (G z).det := isUnit_iff_ne_zero.mpr (actualWritten_lorentz_det_negative H.g H.lorentz p hz).ne
  apply other_end_actual_corner_two_raised_conormals_have_exact_signed_lowering G z W hDet
    (chartB_symm H.g H.lorentz p z) qNeg qPos
  · rw [hENeg]; exact hTNeg
  · rw [hEPos]; exact hTPos
  · rw [hENeg]; exact hNNeg
  · rw [hEPos]; exact hNPos

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
