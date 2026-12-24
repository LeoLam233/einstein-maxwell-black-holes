import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- At a genuine single-sided ordinary point, the separated exterior
label must be the germ of the exterior itself. This is a uniqueness
statement about the original topological labels, not a redefinition. -/
theorem other_end_actual_single_connected_side_forces_original_label
    {M : Type*} [TopologicalSpace M] (D : Set M) (p : M) (hD : IsOpen D)
    (hCof : ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (D ∩ V))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels D))
    (hl : l.point = p) :
    l.germ = 𝓝[D] p := by
  let A : OriginalLocalExteriorBranchPair D p :=
    { pos := D
      neg := ∅
      window := univ
      window_nhds := Filter.univ_mem
      pos_open := hD
      neg_open := isOpen_empty
      disjoint_sides := by simp
      pos_in := Subset.rfl
      neg_in := empty_subset _
      cover := by simp
      pos_cofinal := hCof
      neg_cofinal := by intro U hU; exact ⟨U,hU,Subset.rfl,by rw [empty_inter]; exact isPreconnected_empty⟩ }
  rcases original_local_exterior_any_label_equals_one_of_two_actual_germs D p A l hl with h|h
  · exact h.2
  · have hh : p ∈ closure (∅ : Set M) := h.1
    simp at hh

end
end EMClassification
#print axioms EMClassification.other_end_actual_single_connected_side_forces_original_label
