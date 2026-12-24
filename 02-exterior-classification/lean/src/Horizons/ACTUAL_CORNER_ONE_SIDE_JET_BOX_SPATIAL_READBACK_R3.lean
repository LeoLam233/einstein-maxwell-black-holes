import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_WINDOW_R2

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

omit [MeasurableSpace M] [BorelSpace M] in theorem physical_spatial_jet_window_matches_both_original_jets
    (B : H.OriginalOneSideCornerJetBox p) (x : SpaceModel) (hx : x ∈ B.physicalSpatialJetWindow) :
    let R := originalCornerVerticalTrueRightInverse B.axis B.unit_axis
    let A := originalCornerVerticalAffine B.axis
    (DifferentiableAt ℝ B.bPlus x ∧ B.jp (R x) = normOriginalWedgeFirstJet (B.bPlus ∘ A) (R x)) ∧
    (DifferentiableAt ℝ B.bMinus x ∧ B.jq (R x) = normOriginalWedgeFirstJet (B.bMinus ∘ A) (R x)) := by
  dsimp only
  let R := originalCornerVerticalTrueRightInverse B.axis B.unit_axis
  let y := R x
  let A := originalCornerVerticalAffine B.axis
  have hy : y ∈ B.room ∩ originalWedgeEpigraph B.lip (ball (0:SpaceModel) B.v) B.top := hx
  obtain ⟨hy0,hyB,hyl,hyt⟩ := hy
  have hB := ball_subset_closedBall hyB
  have hyT : y.2 ∈ Ioo (-B.top) B.top := ⟨(B.sameSide y.1 hB).1.1.trans hyl,hyt⟩
  have hR : A y = x := original_corner_vertical_true_right_inverse_reads_same_spatial B.axis B.unit_axis x
  have hA : A y = y.2 • B.axis+y.1 := original_corner_vertical_affine_reads_actual_point B.axis y.1 y.2
  have hP := B.physicalJet (A y)
    (by rw [hA]; exact (B.actualMargin y.1 hB y.2 hyT hyl).1)
    (by rw [hA]; exact (((B.sameSide y.1 hB).2.2 y.2 hyT).mpr hyl).1)
  rw [hR] at hP
  have hE := B.exactJets y ⟨hy0,hB,hyl,hyt⟩
  exact ⟨⟨hP.1.differentiableAt (by simp),hE.1⟩,⟨hP.2.1.differentiableAt (by simp),hE.2⟩⟩

omit [MeasurableSpace M] [BorelSpace M] in theorem same_box_center_continuations_have_original_first_jet (B : H.OriginalOneSideCornerJetBox p) :
    (ContDiffAt ℝ ∞ B.upperSpatialContinuation 0 ∧ fderiv ℝ B.upperSpatialContinuation 0 =
      originalCornerVerticalSlopeRead (B.jp 0).2) ∧
    (ContDiffAt ℝ ∞ B.lowerSpatialContinuation 0 ∧ fderiv ℝ B.lowerSpatialContinuation 0 =
      originalCornerVerticalSlopeRead (B.jq 0).2) := by
  have h0 : originalCornerVerticalTrueRightInverse B.axis B.unit_axis 0 ∈ B.room := by
    rw [map_zero]
    exact B.room0
  have hP := horizon_corner_continued_spatial_height_same_lip_first_jet B.axis B.unit_axis
    B.bPlus B.jp B.room B.room_open B.jp_smooth B.physicalSpatialJetWindow
    B.physical_spatial_jet_window_actual_open 0 B.zero_mem_closure_physical_spatial_jet_window h0
    (fun x hx => (B.physical_spatial_jet_window_matches_both_original_jets x hx).1)
  have hQ := horizon_corner_continued_spatial_height_same_lip_first_jet B.axis B.unit_axis
    B.bMinus B.jq B.room B.room_open B.jq_smooth B.physicalSpatialJetWindow
    B.physical_spatial_jet_window_actual_open 0 B.zero_mem_closure_physical_spatial_jet_window h0
    (fun x hx => (B.physical_spatial_jet_window_matches_both_original_jets x hx).2)
  dsimp only at hP hQ
  rw [map_zero] at hP hQ
  exact ⟨hP,hQ⟩


end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.physical_spatial_jet_window_matches_both_original_jets
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_center_continuations_have_original_first_jet
