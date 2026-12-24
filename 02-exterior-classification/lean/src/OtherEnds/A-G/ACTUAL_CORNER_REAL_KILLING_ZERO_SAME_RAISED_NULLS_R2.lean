import integration_tod3.RestActualInnerCornerContinuationKilling
import TOD6_OTHER_END_ACTUAL_CORNER_REAL_CONTINUED_HEIGHTS_SIGNED_NULL_DUALS_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_COVECTOR_WRITTEN_READ_R3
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

/-- The original Killing value (not an auxiliary stationary field)
annihilates both physical nulls dual to the very same signed heights. -/
theorem actual_corner_original_Killing_pairs_zero_with_same_raised_nulls
    (D : H.OriginalOneSideCornerJetBox p) :
    let G := coordTensor H.g p
    let z := extChartAt STModel p p
    let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    let uNeg := chartBackward p p (-chartGradient G qNeg z)
    let uPos := chartBackward p p (-chartGradient G qPos z)
    H.g p (H.T p) uNeg = 0 ∧ H.g p (H.T p) uPos = 0 := by
  intro G z qNeg qPos uNeg uPos
  let e := extChartAt STModel p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hp
  have hT := Tod4.writtenGenerator_eq_actual H p z hz
  change Tod4.writtenGenerator H.flow p z = chartForward p (e.symm (e p)) (H.T (e.symm (e p))) at hT
  rw [e.left_inv hp] at hT
  obtain ⟨hPos,hNeg⟩ := Tod3.RestHarmonic.rest_mass_actual_same_corner_continued_normal_annihilates_original_T D
  rw [hT] at hPos hNeg
  obtain ⟨_,_,_,_,_,_,hLower,hUpper⟩ := D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  have hNegB := hLower (chartForward p p (H.T p))
  have hPosB := hUpper (chartForward p p (H.T p))
  change qNeg (chartForward p p (H.T p)) = -chartB G z (-chartGradient G qNeg z) (chartForward p p (H.T p)) at hNegB
  change -qPos (chartForward p p (H.T p)) = chartB G z (-chartGradient G qPos z) (chartForward p p (H.T p)) at hPosB
  rw [hNeg] at hNegB
  have hNegB' : chartB G z (-chartGradient G qNeg z) (chartForward p p (H.T p)) = 0 := neg_eq_zero.mp hNegB.symm
  rw [hPos,neg_zero] at hPosB
  have hRead (k : SpaceTimeModel) :
      chartB G z k (chartForward p p (H.T p)) = H.g p (H.T p) (chartBackward p p k) := by
    change chartB (coordTensor H.g p) (extChartAt STModel p p) k
      (chartForward p p (H.T p)) = _
    rw [chartB_read_at_source H.g p p hp, chartBackward_forward p p hp,
      actualMetric_symmetry H.g H.lorentz p]
  exact ⟨(hRead _).symm.trans hNegB', (hRead _).symm.trans hPosB.symm⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actual_corner_original_Killing_pairs_zero_with_same_raised_nulls
