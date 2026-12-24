import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_FRAME_FINITE_CHART_OFFSET
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Finite *closed* pieces are important here: their actual orthonormal
frame complements are compact, unlike arbitrary open chart restrictions. -/
theorem other_end_actual_compact_native_marked_phases_have_finitely_many_closed_patches_inside_their_chosen_chart_neighborhoods
    {P:Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    (U:P→Set P) (hU:∀ x,U x∈𝓝 x) :
    ∃ C:P→Set P,∃ I:Finset P, (∀ x,IsClosed (C x) ∧ IsCompact (C x) ∧ C x⊆U x) ∧
      ∀ y:P,∃ x∈I,y∈interior (C x) := by
  classical
  choose C hC hCl hSub using fun x:P => exists_mem_nhds_isClosed_subset (hU x)
  have hAll : (univ:Set P)⊆⋃ x:P,interior (C x) := by
    intro y _
    exact mem_iUnion.mpr ⟨y,mem_interior_iff_mem_nhds.mpr (hC y)⟩
  obtain ⟨I,hI⟩:=isCompact_univ.elim_finite_subcover (fun x => interior (C x)) (fun _ => isOpen_interior) hAll
  refine ⟨C,I,fun x => ⟨hCl x,(hCl x).isCompact,hSub x⟩,?_⟩
  intro y
  obtain ⟨x,hx⟩:=mem_iUnion.mp (hI (mem_univ y))
  obtain ⟨hi,hy⟩:=mem_iUnion.mp hx
  exact ⟨x,hi,hy⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_compact_native_marked_phases_have_finitely_many_closed_patches_inside_their_chosen_chart_neighborhoods
