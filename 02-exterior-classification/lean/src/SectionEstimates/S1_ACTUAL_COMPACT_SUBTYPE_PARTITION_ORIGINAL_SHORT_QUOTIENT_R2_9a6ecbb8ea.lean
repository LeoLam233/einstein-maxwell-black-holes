import TOD4_TOD5_S1_ACTUAL_THE_TRUE_FINITE_MANIFOLD_PARTITION_KEEPS_MASS_AND_ACTIVE_CLOSED_SUPPORT_IN_EACH_RECEIVING_CHART
namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

/-- Compactness of the actual smooth base supports is essential
when returning a partition weight to the original short
quotient. Zero extension does not introduce an active support
point at the boundary of that ambient span. -/
theorem actualS1_compact_native_partition_zero_extension_has_exactly_the_same_original_closed_support
    {Q : Type*} [TopologicalSpace Q] [T2Space Q] (O : Set Q)
    (χ : O→ℝ) (χK : HasCompactSupport χ) :
    ∃ ψ : Q→ℝ,
      (∀ z : O,ψ z.val=χ z) ∧
      tsupport ψ=(Subtype.val : O→Q) '' tsupport χ := by
  classical
  let ψ (z : Q) := if h : z∈O then χ ⟨z,h⟩ else 0
  have same (z : O) : ψ z.val=χ z := by
    dsimp only [ψ]
    split
    · rfl
    · rename_i J
      exact (J z.property).elim
  refine ⟨ψ,same,subset_antisymm ?_ ?_⟩
  · have ss : support ψ⊆(Subtype.val : O→Q) '' tsupport χ := by
      intro z Z
      by_cases C : z∈O
      · exact ⟨⟨z,C⟩,subset_closure (fun J=>Z ((same ⟨z,C⟩).trans J)),rfl⟩
      · exact (Z (by
          unfold ψ
          split
          · rename_i R
            exact (C R).elim
          · rfl)).elim
    exact closure_minimal ss (χK.image continuous_subtype_val).isClosed
  · rintro _ ⟨z,Z,rfl⟩
    apply mem_closure_iff_nhds.mpr
    intro N N0
    have T : (Subtype.val : O→Q) ⁻¹' N∈𝓝 z :=
      continuous_subtype_val.continuousAt.tendsto N0
    obtain ⟨w,W,X⟩ := mem_closure_iff_nhds.mp Z _ T
    exact ⟨w.val,W,fun E=>X ((same w).symm.trans E)⟩

/-- The actual chart takes the ambient closed weight support to
the support of its own local written weight when the point is
inside the real source. This is the converse needed to use the
ambient inverse derivative price at active span points. -/
theorem actualS1_a_true_receiving_chart_writes_every_active_ambient_partition_weight_at_its_local_inverse
    {Q : Type*} [TopologicalSpace Q]
    (e : OpenPartialHomeomorph Q SpaceModel) (ψ : Q→ℝ)
    (q : Q) (Qe : q∈e.source) (W : q∈tsupport ψ) :
    e q∈tsupport (ψ∘e.symm) := by
  apply mem_closure_iff_nhds.mpr
  intro N NN
  have C := e.continuousOn.continuousAt (e.open_source.mem_nhds Qe)
  have B : e ⁻¹' N∈𝓝 q := C.tendsto NN
  obtain ⟨y,Y,S⟩ := mem_closure_iff_nhds.mp W _
    (inter_mem B (e.open_source.mem_nhds Qe))
  exact ⟨e y,Y.1,by change ψ (e.symm (e y))≠0; rw [e.left_inv Y.2]; exact S⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_compact_native_partition_zero_extension_has_exactly_the_same_original_closed_support
#print axioms EMClassification.Tod4.actualS1_a_true_receiving_chart_writes_every_active_ambient_partition_weight_at_its_local_inverse
