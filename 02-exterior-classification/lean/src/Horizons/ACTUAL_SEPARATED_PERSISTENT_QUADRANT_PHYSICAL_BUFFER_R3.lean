import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_QUADRANT_READBACK_R3
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_ENTIRE_COVER
import TOD6_HORIZON_ACTUAL_SEPARATED_TWO_AMBIENT_MODEL_BUFFERS_COMMON_WINDOW
import TOD6_HORIZON_ACTUAL_CORNER_CANONICAL_QUADRANT_CLOSED
open Set Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y Z : Type*} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem original_actual_persistent_quadrants_produce_physical_buffer
    (E U : Set X) (hU : IsOpen U) (p : X) (hpU : p ∈ U)
    (a : OpenPartialHomeomorph X (Y × (ℝ × ℝ)))
    (b : OpenPartialHomeomorph X (Z × (ℝ × ℝ)))
    (ha : U ⊆ a.source) (hb : U ⊆ b.source)
    (hDis : ∀ w ∈ U, ¬(a w ∈ originalCornerPositiveQuadrant ∧ b w ∈ originalCornerPositiveQuadrant))
    (hUnion : ∀ w ∈ U, w ∈ E ↔ a w ∈ originalCornerPositiveQuadrant ∨ b w ∈ originalCornerPositiveQuadrant)
    (hClA : ∀ w ∈ U, w ∈ closure (a.source ∩ a ⁻¹' originalCornerPositiveQuadrant) ↔
      a w ∈ originalCornerClosedQuadrant)
    (hClB : ∀ w ∈ U, w ∈ closure (b.source ∩ b ⁻¹' originalCornerPositiveQuadrant) ↔
      b w ∈ originalCornerClosedQuadrant) :
    ∃ U' : Set X, IsOpen U' ∧ p ∈ U' ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)), IsCompact K ∧
        OriginalExteriorSideGerm.point ⁻¹' U' ⊆ K := by
  let V := U ∩ a ⁻¹' originalCornerPositiveQuadrant
  let W := U ∩ b ⁻¹' originalCornerPositiveQuadrant
  obtain ⟨e,he⟩ := original_actual_two_quadrants_supply_same_closed_model_chart_ambient_readback
    E U hU a b ha hb hDis hUnion hClA
  obtain ⟨f,hf⟩ := original_actual_two_quadrants_supply_same_closed_model_chart_ambient_readback
    E U hU b a hb ha (fun x hx hd => hDis x hx ⟨hd.2,hd.1⟩)
    (fun x hx => (hUnion x hx).trans or_comm) hClB
  have hCover := original_actual_persistent_two_labels_cover_entire_projection_window E U V W
    (fun q hq => original_local_labelled_branch_pair_from_two_actual_quadrant_charts
      E q U hU hq a b ha hb hDis hUnion)
  have hpA : p ∈ (a.restrOpen U hU).source := ⟨ha hpU,hpU⟩
  have hpB : p ∈ (b.restrOpen U hU).source := ⟨hb hpU,hpU⟩
  exact original_actual_separated_two_ambient_chart_buffers_one_common_open_window
    E p U hU hpU _ _ hCover _ _ _ _ original_corner_exact_closed_quadrant_isClosed
    original_corner_exact_closed_quadrant_isClosed hpA hpB e f
    (fun x => (he x).trans (congrFun (OpenPartialHomeomorph.coe_restrOpen a hU) x.val.point).symm)
    (fun x => (hf x).trans (congrFun (OpenPartialHomeomorph.coe_restrOpen b hU) x.val.point).symm)

end
end EMClassification
#print axioms EMClassification.original_actual_persistent_quadrants_produce_physical_buffer