import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_GERM_SUPPORT
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CENTER_NULL_NORMALS_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3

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

theorem same_box_actual_lip_axial_slope_gap_persists
    (D : H.OriginalOneSideCornerJetBox p) :
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),
      fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y) D.axis <
      fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y) D.axis := by
  let V := OriginalCornerTransversePlane D.axis
  let s := D.spatialActualLip
  let P := D.upperSpatialContinuation
  let Q := D.lowerSpatialContinuation
  have hJ := D.same_box_center_continuations_have_original_first_jet
  have h₀ := D.same_box_lip_actual_spatial_time_and_side_near_center.self_of_nhds
  have hs : Tendsto s (𝓝 (0:V)) (𝓝 (0:SpaceModel)) := by
    simpa only [s,D.spatialActualLip_zero] using h₀.1.continuousAt.tendsto
  have hPC : ContinuousAt (fderiv ℝ P) (0:SpaceModel) :=
    ((hJ.1.1.of_le (by simp : (0+1:WithTop ENat) ≤ ∞)).fderiv_right_succ).continuousAt
  have hQC : ContinuousAt (fderiv ℝ Q) (0:SpaceModel) :=
    ((hJ.2.1.of_le (by simp : (0+1:WithTop ENat) ≤ ∞)).fderiv_right_succ).continuousAt
  have hPos := D.same_box_center_actual_normal_data
  dsimp only at hPos
  have h : fderiv ℝ Q 0 D.axis < fderiv ℝ P 0 D.axis := by
    change fderiv ℝ D.lowerSpatialContinuation 0 D.axis < fderiv ℝ D.upperSpatialContinuation 0 D.axis
    rw [hJ.1.2,hJ.2.2]
    have hP := original_corner_ambient_conormal_reads_physical_columns D.frame
      (originalCornerVerticalSlopeRead (D.jp 0).2) D.axis
    have hQ := original_corner_ambient_conormal_reads_physical_columns D.frame
      (originalCornerVerticalSlopeRead (D.jq 0).2) D.axis
    have h := hPos.2.2.1
    change originalCornerAmbientConormal D.frame (originalCornerVerticalSlopeRead (D.jp 0).2) (D.frame (0,D.axis)) <
      originalCornerAmbientConormal D.frame (originalCornerVerticalSlopeRead (D.jq 0).2) (D.frame (0,D.axis)) at h
    rw [hP.2,hQ.2] at h
    exact neg_lt_neg_iff.mp h
  let F := fun x : SpaceModel => (fderiv ℝ Q x D.axis,fderiv ℝ P x D.axis)
  have hF : ContinuousAt F (0:SpaceModel) :=
    (hQC.clm_apply continuousAt_const).prodMk (hPC.clm_apply continuousAt_const)
  let U : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hU : IsOpen U := isOpen_lt continuous_fst continuous_snd
  exact hs.eventually (hF.tendsto.eventually (hU.mem_nhds h))

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_actual_lip_axial_slope_gap_persists
