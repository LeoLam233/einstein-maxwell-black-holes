import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EXACT_PROJECTION_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem original_actual_persistent_two_labels_cover_entire_projection_window
    (E U V W : Set X)
    (h : ∀ p ∈ U, ∃ B : OriginalLocalExteriorBranchPair E p, B.pos = V ∧ B.neg = W) :
    OriginalExteriorSideGerm.point (sheets:=originalExteriorSideLabels E) ⁻¹' U ⊆
      OriginalExteriorSideGerm.sideWindow U V ∪ OriginalExteriorSideGerm.sideWindow U W := by
  intro l hl
  obtain ⟨B,hV,hW⟩ := h l.point hl
  rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E l.point B l rfl with hP|hN
  · left
    change l.point ∈ U ∧ V ∈ l.germ
    refine ⟨hl,?_⟩
    rw [hP.2,←hV]
    exact self_mem_nhdsWithin
  · right
    change l.point ∈ U ∧ W ∈ l.germ
    refine ⟨hl,?_⟩
    rw [hN.2,←hW]
    exact self_mem_nhdsWithin

end
end EMClassification
#print axioms EMClassification.original_actual_persistent_two_labels_cover_entire_projection_window