import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_MODEL_CHART_READBACK_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_TWO_QUADRANT_LABELS_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y Z : Type*} [TopologicalSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem original_local_closure_does_not_change_after_open_clip_readback
    (U V : Set X) (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    x ∈ closure (U ∩ V) ↔ x ∈ closure V := by
  refine ⟨fun h => closure_mono (inter_subset_right : U ∩ V ⊆ V) h,?_⟩
  intro h
  apply mem_closure_iff_nhds.mpr
  intro W hw
  obtain ⟨y,hy,hyV⟩ := mem_closure_iff_nhds.mp h (W∩U) (inter_mem hw (hU.mem_nhds hx))
  exact ⟨y,hy.1,hy.2,hyV⟩

theorem original_actual_two_quadrants_supply_same_closed_model_chart_ambient_readback
    (E U : Set X) (hU : IsOpen U)
    (a : OpenPartialHomeomorph X (Y × (ℝ × ℝ)))
    (b : OpenPartialHomeomorph X (Z × (ℝ × ℝ)))
    (hA : U ⊆ a.source) (hB : U ⊆ b.source)
    (hDis : ∀ w ∈ U, ¬(a w ∈ originalCornerPositiveQuadrant ∧ b w ∈ originalCornerPositiveQuadrant))
    (hIs : ∀ w ∈ U, w ∈ E ↔ a w ∈ originalCornerPositiveQuadrant ∨ b w ∈ originalCornerPositiveQuadrant)
    (hCl : ∀ w ∈ U, w ∈ closure (a.source ∩ a ⁻¹' originalCornerPositiveQuadrant) ↔
      a w ∈ originalCornerClosedQuadrant) :
    let V := U ∩ a ⁻¹' (originalCornerPositiveQuadrant : Set (Y × (ℝ × ℝ)))
    ∃ F : (((OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U V :
        Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)))) ≃ₜ
      ↥((a.restrOpen U hU).target ∩ originalCornerClosedQuadrant)), ∀ x, (F x : Y × (ℝ × ℝ)) = a x.val.point := by
  dsimp only
  let V := U ∩ a ⁻¹' (originalCornerPositiveQuadrant : Set (Y × (ℝ × ℝ)))
  let W := U ∩ b ⁻¹' (originalCornerPositiveQuadrant : Set (Z × (ℝ × ℝ)))
  refine original_actual_persistent_branch_chart_on_closed_model_reads_ambient E U V W hU ?_ a _ hA ?_
  · intro p hp
    exact original_local_labelled_branch_pair_from_two_actual_quadrant_charts E p U hU hp a b hA hB hDis hIs
  · intro x hx
    have hEq : V = U ∩ (a.source ∩ a ⁻¹' originalCornerPositiveQuadrant) := by
      ext z
      exact ⟨fun hz => ⟨hz.1,hA hz.1,hz.2⟩,fun hz => ⟨hz.1,hz.2.2⟩⟩
    rw [hEq,original_local_closure_does_not_change_after_open_clip_readback U _ hU hx]
    exact hCl x hx

end
end EMClassification
#print axioms EMClassification.original_local_closure_does_not_change_after_open_clip_readback
#print axioms EMClassification.original_actual_two_quadrants_supply_same_closed_model_chart_ambient_readback