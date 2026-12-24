import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CONTINUED_GAP_POSITIVE_GERM_R4
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_TWO_GAP_LOCAL_CHART_R2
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

theorem same_box_actual_raw_gap_coordinates_form_local_quadrant_chart
    (D : H.OriginalOneSideCornerJetBox p) :
    let V := OriginalCornerTransversePlane D.axis
    let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
    let P := D.upperSpatialContinuation ∘ T
    let Q := D.lowerSpatialContinuation ∘ T
    ∃ E : OpenPartialHomeomorph ((V × ℝ) × ℝ) (V × (ℝ × ℝ)),
      0 ∈ E.source ∧ E 0 = 0 ∧
      (∀ w, E w = (w.1.1,(w.2-Q w.1,P w.1-w.2))) ∧
      ContDiffAt ℝ ∞ E.symm (E 0) := by
  dsimp only
  let V := OriginalCornerTransversePlane D.axis
  let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let P := D.upperSpatialContinuation
  let Q := D.lowerSpatialContinuation
  have hJ := D.same_box_center_continuations_have_original_first_jet
  have hP : ContDiffAt ℝ ∞ P (T (0:V × ℝ)) := by simpa only [map_zero] using hJ.1.1
  have hQ : ContDiffAt ℝ ∞ Q (T (0:V × ℝ)) := by simpa only [map_zero] using hJ.2.1
  have hPC := hP.comp (0:V × ℝ) T.contDiff.contDiffAt
  have hQC := hQ.comp (0:V × ℝ) T.contDiff.contDiffAt
  have hPD := ((hP.differentiableAt (by simp)).hasFDerivAt.comp (0:V × ℝ) T.hasFDerivAt).fderiv
  have hQD := ((hQ.differentiableAt (by simp)).hasFDerivAt.comp (0:V × ℝ) T.hasFDerivAt).fderiv
  have hT : T ((0:V),(1:ℝ)) = D.axis := by
    change (0:V).val+(1:ℝ) • D.axis = D.axis
    simp
  have hGap (w : (V × ℝ) × ℝ) (h0 : w = 0) :
      fderiv ℝ (P ∘ T) w.1 (0,1) - fderiv ℝ (Q ∘ T) w.1 (0,1) ≠ 0 := by
    subst w
    change fderiv ℝ (P ∘ T) 0 (0,1)-fderiv ℝ (Q ∘ T) 0 (0,1) ≠ 0
    rw [hPD,hQD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,map_zero]
    change fderiv ℝ P 0 (T (0,1))-fderiv ℝ Q 0 (T (0,1)) ≠ 0
    rw [hT]
    have h := D.same_box_actual_lip_axial_slope_gap_persists.self_of_nhds
    rw [D.spatialActualLip_zero] at h
    exact (sub_pos.mpr h).ne'
  obtain ⟨E,h0,hE,hInv⟩ := original_corner_actual_two_gap_local_chart (P ∘ T) (Q ∘ T) (0:(V × ℝ) × ℝ)
    hPC hQC (hGap 0 rfl)
  have hTime0 : D.timeActualLip (0:V) = 0 := by
    change D.bPlus (D.spatialActualLip 0) = 0
    rw [D.spatialActualLip_zero,D.hp0]
  have h := D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  rw [hTime0,D.spatialActualLip_zero] at h
  refine ⟨E,h0,?_,hE,hInv⟩
  rw [hE]
  change ((0:V),(0-Q (T 0),P (T 0)-0)) = 0
  have hP0 : P 0 = 0 := h.1.symm
  have hQ0 : Q 0 = 0 := h.2.symm
  simp only [map_zero,hP0,hQ0,sub_zero]
  rfl

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_actual_raw_gap_coordinates_form_local_quadrant_chart
