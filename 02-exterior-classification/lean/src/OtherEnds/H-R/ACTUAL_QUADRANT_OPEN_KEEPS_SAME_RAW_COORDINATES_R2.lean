import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SIGN_CYLINDER_R7
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_ACTUAL_GAP_QUADRANT_CHART_R7
import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_EXTERIOR_TWO_POSITIVE_GAPS_R5
import TOD6_HORIZON_ACTUAL_SEPARATED_SAME_QUADRANT_PATCH_CONNECTED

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

theorem same_box_quadrant_open_sign_retains_exact_raw_coordinates
    (D : H.OriginalOneSideCornerJetBox p) :
    let V := OriginalCornerTransversePlane D.axis
    let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
    ∃ E : OpenPartialHomeomorph ((V × ℝ) × ℝ) (V × (ℝ × ℝ)),
      ∃ W : Set ((V × ℝ) × ℝ),
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ E.source ∧ E 0 = 0 ∧ ContDiffAt ℝ ∞ E.symm (E 0) ∧
        (∀ w, E w = (w.1.1,(w.2-D.lowerSpatialContinuation (T w.1),D.upperSpatialContinuation (T w.1)-w.2))) ∧
        ∀ w ∈ W,
          let x := T w.1
          let Φ := (extChartAt STModel p).symm (extChartAt STModel p p+D.frame (w.2,x))
          E w ∈ originalCornerPositiveQuadrant ↔ D.lip (w.1.1:SpaceModel) < w.1.2 ∧ Φ ∈ H.outside := by
  dsimp only
  let V := OriginalCornerTransversePlane D.axis
  let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let P := D.upperSpatialContinuation ∘ T
  let Q := D.lowerSpatialContinuation ∘ T
  obtain ⟨E,hE0,h0,hE,hInv⟩ := D.same_box_actual_raw_gap_coordinates_form_local_quadrant_chart
  obtain ⟨v,hv,c,hc,hSign⟩ := D.same_box_continued_gap_has_original_side_sign_on_common_cylinder
  let A : Set (V × ℝ) := ball 0 v ×ˢ Ioo (-c) c
  let B : Set (V × ℝ) := A ∩ T ⁻¹' ball (0:SpaceModel) D.R
  let W : Set ((V × ℝ) × ℝ) := (B ×ˢ Ioo (-D.d) D.d) ∩ E.source
  have hB : IsOpen B := (isOpen_ball.prod isOpen_Ioo).inter (isOpen_ball.preimage T.continuous)
  have hW : IsOpen W := (hB.prod isOpen_Ioo).inter E.open_source
  have h0B : (0:V × ℝ) ∈ B := by
    exact ⟨⟨mem_ball_self hv,⟨neg_lt_zero.mpr hc,hc⟩⟩,by change T (0:V × ℝ) ∈ ball (0:SpaceModel) D.R; rw [map_zero]; exact mem_ball_self D.R_pos⟩
  have h0W : (0:(V × ℝ) × ℝ) ∈ W := ⟨⟨h0B,⟨neg_lt_zero.mpr D.d_pos,D.d_pos⟩⟩,hE0⟩
  refine ⟨E,W,hW,h0W,(fun w hw => hw.2),h0,hInv,hE,?_⟩
  intro w hw
  let x := T w.1
  obtain ⟨⟨⟨⟨hy,ht⟩,hx⟩,hτ⟩,_⟩ := hw
  have hSp : x = (w.1.1:SpaceModel)+w.1.2 • D.axis := rfl
  have hR := hSign w.1.1 hy w.1.2 ht
  dsimp only at hR
  rw [←hSp] at hR
  have hAct := (D.actual (w.2,x) ⟨hτ,hx⟩).1
  rw [hE]
  change (0 < w.2-D.lowerSpatialContinuation x ∧ 0 < D.upperSpatialContinuation x-w.2) ↔ _
  constructor
  · intro h
    have hO := hR.1.mp (sub_pos.mpr ((sub_pos.mp h.1).trans (sub_pos.mp h.2)))
    have hRead := hR.2 hO
    rw [hRead.1,hRead.2] at h
    exact ⟨hO,hAct.mpr ⟨sub_pos.mp h.1,sub_pos.mp h.2⟩⟩
  · rintro ⟨hl,hOut⟩
    have hRead := hR.2 hl
    rw [hRead.1,hRead.2]
    exact ⟨sub_pos.mpr (hAct.mp hOut).1,sub_pos.mpr (hAct.mp hOut).2⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_quadrant_open_sign_retains_exact_raw_coordinates
