import TOD6_HORIZON_ACTUAL_SEPARATED_MUTUAL_CONNECTED_REFINEMENTS
open Set Filter
open scoped Topology
namespace EMClassification
variable {X : Type*} [TopologicalSpace X]

theorem original_corner_candidate_label_meets_one_actual_branch
    (p : X) (D C C' W E : Set X) (hD : p ∈ closure D)
    (hW : W ∈ 𝓝 p) (hDE : D ⊆ E) (hC : E∩W ⊆ C∪C') :
    p ∈ closure (D∩C) ∨ p ∈ closure (D∩C') := by
  have hN : p ∈ closure (D∩W) := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨x,hx,hxd⟩ := mem_closure_iff_nhds.mp hD (V∩W) (inter_mem hV hW)
    exact ⟨x,hx.1,hxd,hx.2⟩
  have hS : D∩W ⊆ (D∩C)∪(D∩C') := by
    intro x h
    rcases hC ⟨hDE h.1,h.2⟩ with h'|h'
    · exact Or.inl ⟨h.1,h'⟩
    · exact Or.inr ⟨h.1,h'⟩
  have h := closure_mono hS hN
  rwa [closure_union] at h

theorem original_corner_different_open_branches_germs_distinct_at_same_point
    (p : X) (C C' : Set X) (hC : p ∈ closure C) (hDis : Disjoint C C') :
    𝓝[C] p ≠ 𝓝[C'] p := by
  intro h
  have hN : NeBot (𝓝[C] p) := mem_closure_iff_nhdsWithin_neBot.mp hC
  have hC' : C' ∈ 𝓝[C] p := h.symm ▸ self_mem_nhdsWithin
  have hempty : ∅ ∈ 𝓝[C] p := by
    rw [←Set.disjoint_iff_inter_eq_empty.mp hDis]
    exact inter_mem self_mem_nhdsWithin hC'
  exact Filter.empty_notMem (𝓝[C] p) hempty

end EMClassification
#print axioms EMClassification.original_corner_candidate_label_meets_one_actual_branch
#print axioms EMClassification.original_corner_different_open_branches_germs_distinct_at_same_point
