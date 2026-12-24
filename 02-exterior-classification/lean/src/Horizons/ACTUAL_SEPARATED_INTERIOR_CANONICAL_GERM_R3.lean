import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_PAIR_HAUSDORFF_R2
open Set Filter
open scoped Topology
namespace EMClassification
variable {X : Type*} [TopologicalSpace X]
noncomputable section

theorem original_local_branch_pair_interior_one_germ
    (E : Set X) (p : X) (hp : p ∈ E) (B : OriginalLocalExteriorBranchPair E p)
    (V : Set X) (hV : V = B.pos ∨ V = B.neg) (hCl : p ∈ closure V) :
    𝓝[V] p = 𝓝 p := by
  have hW : p ∈ B.window := mem_of_mem_nhds B.window_nhds
  have hCV := B.cover ⟨hp,hW⟩
  rcases hV with rfl|rfl
  · rcases hCV with h|h
    · exact inf_eq_left.mpr (Filter.le_principal_iff.mpr (B.pos_open.mem_nhds h))
    · obtain ⟨x,hx,hxp⟩ := mem_closure_iff_nhds.mp hCl _ (B.neg_open.mem_nhds h)
      exact (disjoint_left.mp B.disjoint_sides hxp hx).elim
  · rcases hCV with h|h
    · obtain ⟨x,hx,hxn⟩ := mem_closure_iff_nhds.mp hCl _ (B.pos_open.mem_nhds h)
      exact (disjoint_left.mp B.disjoint_sides hx hxn).elim
    · exact inf_eq_left.mpr (Filter.le_principal_iff.mpr (B.neg_open.mem_nhds h))

theorem original_exterior_interior_all_label_filters_are_actual_nhds
    (E : Set X) (l : OriginalExteriorSideGerm (originalExteriorSideLabels E)) (hp : l.point ∈ E) :
    l.germ = 𝓝 l.point := by
  obtain ⟨V,hV,hCl,hG⟩ := l.actual
  obtain ⟨B,hB⟩ := hV
  exact hG.trans (original_local_branch_pair_interior_one_germ E l.point hp B V hB hCl)

end
end EMClassification
#print axioms EMClassification.original_local_branch_pair_interior_one_germ
#print axioms EMClassification.original_exterior_interior_all_label_filters_are_actual_nhds
