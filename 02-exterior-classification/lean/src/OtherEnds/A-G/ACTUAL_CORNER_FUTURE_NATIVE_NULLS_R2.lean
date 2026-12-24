import TOD6_OTHER_END_ACTUAL_SAME_REFERENCE_MOVES_NULL_FUTURE_SIGN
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
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- The exact two metric-duals of the same continued lip heights are
both future also relative to the actual initial-cut unit normal. -/
theorem actual_corner_raised_nulls_future_relative_to_original_cut
    (D : H.OriginalOneSideCornerJetBox p) (n : TVec p)
    (hn : FutureTimelike H.g H.timeDirection p n)
    (hW : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) :
    let G := coordTensor H.g p
    let z := extChartAt STModel p p
    let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    let kNeg := -chartGradient G qNeg z
    let kPos := -chartGradient G qPos z
    (chartBackward p p kNeg ≠ 0 ∧ H.g p (chartBackward p p kNeg) (chartBackward p p kNeg) = 0 ∧
      H.g p n (chartBackward p p kNeg) < 0) ∧
    (chartBackward p p kPos ≠ 0 ∧ H.g p (chartBackward p p kPos) (chartBackward p p kPos) = 0 ∧
      H.g p n (chartBackward p p kPos) < 0) := by
  intro G z qNeg qPos kNeg kPos
  let w := chartBackward p p (D.frame (1,0))
  let r := H.timeDirection p
  obtain ⟨A,hA⟩ := H.lorentz p
  obtain ⟨hnn,hnr⟩ := hn
  obtain ⟨hww,hwr⟩ := hW
  have hp := mem_extChartAt_source (I := STModel) p
  have readBack (v u : SpaceTimeModel) :
      H.g p (chartBackward p p v) (chartBackward p p u) = chartB G z v u := by
    exact (chartB_read_at_source H.g p p hp v u).symm
  have proveOne (k : SpaceTimeModel) (hk : k ≠ 0) (hkk : chartB G z k k = 0)
      (hkw : chartB G z k (D.frame (1,0)) < 0) :
      chartBackward p p k ≠ 0 ∧ H.g p (chartBackward p p k) (chartBackward p p k) = 0 ∧
        H.g p n (chartBackward p p k) < 0 := by
    have hk' : chartBackward p p k ≠ 0 := by
      intro h
      have h' := chartForward_backward p p hp k
      rw [h,map_zero] at h'
      exact hk h'.symm
    have hzero := (readBack k k).trans hkk
    have hsgn : H.g p (chartBackward p p k) w < 0 := (readBack k _).trans_lt hkw
    have hkn := (other_end_actual_same_reference_moves_null_future_sign
      (H.g p) A (fun a b => hA a b) r n w (chartBackward p p k) (H.timelike_direction p) hnn hww hnr hwr hk' hzero).mp hsgn
    exact ⟨hk',hzero,(actualMetric_symmetry H.g H.lorentz p n _).trans_lt hkn⟩
  obtain ⟨hKN,hKP,hNN,hNP,hCN,hCP,_,_⟩ := D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  exact ⟨proveOne kNeg hKN hNN hCN.2, proveOne kPos hKP hNP hCP.2⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actual_corner_raised_nulls_future_relative_to_original_cut