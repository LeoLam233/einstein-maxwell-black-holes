import TOD4_S1_ACTUAL_FINITE_SMOOTH_ORIGINAL_NATIVE_CUTOFF_COVER_R2

open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The actual original compact piece has a genuine compact ambient
neighborhood inside any prescribed open buffer, by its finite native
chart cover. This is distinct from compactness of a closure in coordinates. -/
theorem actualS1_same_original_compact_piece_has_ambient_compact_neighborhood
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    (K O : Set M) (Kc : IsCompact K) (Oo : IsOpen O) (KO : K⊆O) :
    ∃ P : Set M,IsCompact P ∧ K⊆interior P ∧ P⊆O := by
  classical
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  choose F Fc pF FO using fun p : K=>exists_compact_subset Oo (KO p.property)
  obtain ⟨N,cover⟩ := Kc.elim_finite_subcover (fun p=>interior (F p)) (fun _=>isOpen_interior)
    (fun p P=>mem_iUnion.mpr ⟨⟨p,P⟩,pF ⟨p,P⟩⟩)
  let P := ⋃ p : {p : K // p∈N},F p.val
  have C : IsCompact P := isCompact_iUnion (fun p : {p : K // p∈N}=>Fc p.val)
  have Z (p : K) (P₀ : p∈N) : F p⊆P := subset_iUnion (fun p : {p : K // p∈N}=>F p.val) ⟨p,P₀⟩
  refine ⟨P,C,?_,?_⟩
  · intro x X
    obtain ⟨p,W⟩ := mem_iUnion.mp (cover X)
    obtain ⟨PN,PX⟩ := mem_iUnion.mp W
    exact interior_mono (Z p PN) PX
  · intro x X
    obtain ⟨p,W⟩ := mem_iUnion.mp X
    exact FO p.val W

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_original_compact_piece_has_ambient_compact_neighborhood
