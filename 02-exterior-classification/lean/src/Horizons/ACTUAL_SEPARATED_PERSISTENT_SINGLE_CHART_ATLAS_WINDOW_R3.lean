import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_MODEL_WINDOW_SECOND_COUNTABLE_R3
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_BRANCH_MODEL_CHART_R2
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]

theorem original_actual_persistent_single_chart_supplies_model_window
    (E U A : Set X) (hU : IsOpen U) (p : X) (hpU : p ∈ U)
    (he : ∀ q ∈ U, ∃ B : OriginalLocalExteriorBranchPair E q, B.pos = A ∧ B.neg = ∅)
    (a : OpenPartialHomeomorph X Y) (Q : Set Y) (hUs : U ⊆ a.source)
    (hRead : ∀ q ∈ U, q ∈ closure A ↔ a q ∈ Q) :
    Nonempty (OriginalPersistentExteriorModelWindow E p) := by
  obtain ⟨F⟩ := original_actual_persistent_branch_chart_on_closed_model E U A ∅ hU he a Q hUs hRead
  let V := OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U (∅ : Set X)
  have hV : V = ∅ := by
    ext l
    exact ⟨fun h => by have := l.germ_neBot; exact (Filter.empty_notMem l.germ h.2).elim,fun h => h.elim⟩
  have hEs : SecondCountableTopology ↥V := by
    rw [hV]
    infer_instance
  exact ⟨⟨U,A,∅,hU,hpU,he,F.isEmbedding.secondCountableTopology,hEs⟩⟩

end
end EMClassification
#print axioms EMClassification.original_actual_persistent_single_chart_supplies_model_window