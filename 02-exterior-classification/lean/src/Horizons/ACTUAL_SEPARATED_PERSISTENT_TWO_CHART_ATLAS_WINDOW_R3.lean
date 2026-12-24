import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_MODEL_WINDOW_SECOND_COUNTABLE_R3
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_QUADRANT_MODEL_CHART_R3
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X Y Z : Type*} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SecondCountableTopology Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [SecondCountableTopology Z]

theorem original_actual_persistent_quadrants_supply_model_window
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
    Nonempty (OriginalPersistentExteriorModelWindow E p) := by
  obtain ⟨e⟩ := original_actual_two_quadrants_supply_same_closed_model_chart
    E U hU a b ha hb hDis hUnion hClA
  obtain ⟨f⟩ := original_actual_two_quadrants_supply_same_closed_model_chart
    E U hU b a hb ha (fun q hq h => hDis q hq ⟨h.2,h.1⟩)
    (fun q hq => (hUnion q hq).trans or_comm) hClB
  exact ⟨⟨U,U ∩ a ⁻¹' originalCornerPositiveQuadrant,U ∩ b ⁻¹' originalCornerPositiveQuadrant,hU,
    hpU,fun q hq => original_local_labelled_branch_pair_from_two_actual_quadrant_charts
      E q U hU hq a b ha hb hDis hUnion,e.isEmbedding.secondCountableTopology,
    f.isEmbedding.secondCountableTopology⟩⟩

end
end EMClassification
#print axioms EMClassification.original_actual_persistent_quadrants_supply_model_window