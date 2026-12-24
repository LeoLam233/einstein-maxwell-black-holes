import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_FULL_TOPOLOGY
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Assemble the separated compact cut after the distinguished
truncation. The finite spatial compact core is deliberately an
explicit premise here: from the weaker existing plain set-cover
fields of ClassificationInput this premise has not been derived. -/
theorem ClassificationInput.other_end_actual_same_finite_core_gives_compact_truncated_separated_cut
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside)
    (i : Fin H.endCount) (R : ℝ) (b : Fin H.endCount → ℝ)
    (K : Set M) (hK : IsCompact K)
    (hCover : closure (range H.cut.inclusion) ⊆ K ∪
      ⋃ j, endTail (H.finiteEnds j).ι (b j))
    (hi : endTail (H.finiteEnds i).ι (b i) ⊆ endTail H.selectedEnd.ι R)
    (hNo : ∀ j, j ≠ i → ∀ x ∈ endTail (H.finiteEnds j).ι (b j),
      ∀ p ∈ H.cutComponent x₀, p.val ≠ x) :
    IsCompact (closure {l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) |
      (∃ p ∈ H.cutComponent x₀, l.point = p.val) ∧ l.point ∉ endTail H.selectedEnd.ι R}) := by
  let _ := H.hausdorff
  let X := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  let C : Set ↥(closure H.outside) := Subtype.val ⁻¹' K
  let π := originalActualExteriorSeparatedProjection H.outside
  have hC : IsCompact C := by
    rw [Subtype.isCompact_iff]
    have hEq : Subtype.val '' C = K ∩ closure H.outside := by
      ext p
      exact ⟨fun ⟨q,hq,he⟩ => he ▸ ⟨hq,q.2⟩,fun h => ⟨⟨p,h.2⟩,h.1,rfl⟩⟩
    rw [hEq]
    exact hK.inter_right isClosed_closure
  have hKC : IsCompact (π ⁻¹' C) :=
    H.original_exterior_actual_separated_projection_compact_preimage C hC
  have hSub : {l : X | (∃ p ∈ H.cutComponent x₀, l.point = p.val) ∧
      l.point ∉ endTail H.selectedEnd.ι R} ⊆ π ⁻¹' C := by
    intro l hl
    obtain ⟨⟨p,hp,hEq⟩,hNL⟩ := hl
    have hpc : p ∈ H.cutInExterior := connectedComponentIn_subset _ _ hp
    obtain ⟨q,hq⟩ := hpc
    have hCover' := hCover (subset_closure ⟨q,hq.trans hEq.symm⟩)
    rcases hCover' with hK|hU
    · exact hK
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hU
      by_cases he : j = i
      · exact (hNL (hi (he ▸ hj))).elim
      · exact (hNo j he l.point hj p hp hEq.symm).elim
  let _ := H.original_exterior_actual_separated_completion_is_Hausdorff
  exact hKC.of_isClosed_subset isClosed_closure (closure_minimal hSub hKC.isClosed)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_finite_core_gives_compact_truncated_separated_cut
