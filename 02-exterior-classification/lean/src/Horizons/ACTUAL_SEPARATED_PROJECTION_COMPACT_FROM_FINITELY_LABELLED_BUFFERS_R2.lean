import TOD6_HORIZON_ACTUAL_COMPACT_BASE_FINITE_WRITTEN_BUFFERS_R3

open Set Function
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- For the physical separated closure projection, finite compact
labelled closed chart pieces above each smaller ambient window
suffice to carry inverse images of arbitrary compact sets. -/
theorem original_separated_projection_compact_preimage_from_label_buffers
    (π : X → Y) (hπ : Continuous π)
    (U : Y → Set Y) (hU : ∀ y, IsOpen (U y)) (hyU : ∀ y, y ∈ U y)
    (C : Y → Set X) (hC : ∀ y, IsCompact (C y))
    (hBuf : ∀ y, π ⁻¹' U y ⊆ C y)
    (K : Set Y) (hK : IsCompact K) : IsCompact (π ⁻¹' K) := by
  have hCov : K ⊆ ⋃ y, U y := fun y _ => mem_iUnion.mpr ⟨y,hyU y⟩
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover U hU hCov
  have hC' : IsCompact (⋃ i : I, C i) := isCompact_iUnion (fun i : I => hC i)
  refine hC'.of_isClosed_subset (hK.isClosed.preimage hπ) ?_
  intro x hx
  have h := hI hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨hI',hUI⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,hI'⟩,hBuf i hUI⟩

end
end EMClassification
#print axioms EMClassification.original_separated_projection_compact_preimage_from_label_buffers
