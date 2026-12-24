import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_GAP_GERM_R2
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

def actualContinuationGap (D : H.OriginalOneSideCornerJetBox p) : SpaceModel → ℝ :=
  D.upperSpatialContinuation-D.lowerSpatialContinuation

theorem same_box_continued_gap_positive_derivative_near_origin
    (D : H.OriginalOneSideCornerJetBox p) :
    ∀ᶠ x in 𝓝 (0:SpaceModel),
      DifferentiableAt ℝ D.actualContinuationGap x ∧ 0 < fderiv ℝ D.actualContinuationGap x D.axis := by
  let P := D.upperSpatialContinuation
  let Q := D.lowerSpatialContinuation
  let g := D.actualContinuationGap
  have hJ := D.same_box_center_continuations_have_original_first_jet
  have hP : ContDiffAt ℝ 1 P 0 := hJ.1.1.of_le (by simp)
  have hQ : ContDiffAt ℝ 1 Q 0 := hJ.2.1.of_le (by simp)
  have hG : ContDiffAt ℝ 1 g 0 := hP.sub hQ
  have hG' : ContinuousAt (fun x => fderiv ℝ g x D.axis) (0:SpaceModel) :=
    (hG.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const
  have hCenter := D.same_box_actual_lip_axial_slope_gap_persists.self_of_nhds
  rw [D.spatialActualLip_zero] at hCenter
  have h0 : 0 < fderiv ℝ g 0 D.axis := by
    rw [show fderiv ℝ g 0 = fderiv ℝ P 0-fderiv ℝ Q 0 from
      ((hP.differentiableAt (by simp)).hasFDerivAt.sub (hQ.differentiableAt (by simp)).hasFDerivAt).fderiv,
      sub_apply]
    exact sub_pos.mpr hCenter
  exact ((hG.eventually (by simp)).mono (fun _ h => h.differentiableAt (by simp))).and
    (hG'.tendsto.eventually (Ioi_mem_nhds h0))

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_continued_gap_positive_derivative_near_origin
