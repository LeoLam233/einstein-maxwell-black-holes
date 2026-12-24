import TOD4_TOD5_S1_ACTUAL_TRUE_COMPATIBLE_VISIBLE_HEIGHT_ROOMS_GLUE_ONE_COMPACT_LABELLED_GRAPH_OVER_THEIR_OWN_BASE_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- It is enough to verify the true two chart contacts near the
overlap of the closed buffers over the original compact cut
projection. The open common neighborhood is obtained by
discarding the pairwise failures outside that projection.
The visible set can be one-sided or collapsed at its edge. -/
theorem actualS1_finitely_many_true_buffered_rooms_get_one_open_overlap_domain_from_local_agreement_over_the_selected_cut
    {Q X ι : Type*} [TopologicalSpace Q] [Finite ι]
    (K B : Set Q) (L : ι→Set Q) (Lc : ∀ i,IsClosed (L i))
    (cov : K⊆⋃ i,interior (L i)) (γ : ι→Q→X)
    (germ : ∀ i j,∀ x∈K,x∈L i→x∈L j→
      ∀ᶠ y in 𝓝 x,y∈B→γ i y=γ j y) :
    ∃ N : Set Q,IsOpen N ∧ K⊆N ∧ N⊆⋃ i,interior (L i) ∧
      ∀ i j,∀ y∈N∩B,y∈L i→y∈L j→γ i y=γ j y := by
  let A (i j : ι) : Set Q := Bᶜ∪{y|γ i y=γ j y}
  let G (i j : ι) : Set Q := (L i∩L j)ᶜ∪interior (A i j)
  let N₀ : Set Q := ⋂ i,⋂ j,G i j
  let U : Set Q := ⋃ i,interior (L i)
  let N := U∩N₀
  have Go (i j : ι) : IsOpen (G i j) :=
    ((Lc i).inter (Lc j)).isOpen_compl.union isOpen_interior
  have No : IsOpen N := (isOpen_iUnion fun _=>isOpen_interior).inter
    (isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>Go i j)
  have K₀ : K⊆N₀ := by
    intro x X
    refine mem_iInter.mpr fun i=>mem_iInter.mpr fun j=>?_
    by_cases W : x∈L i∩L j
    · apply Or.inr
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [germ i j x X W.1 W.2] with y E
      by_cases Y : y∈B
      · exact Or.inr (E Y)
      · exact Or.inl Y
    · exact Or.inl W
  refine ⟨N,No,fun x X=>⟨cov X,K₀ X⟩,inter_subset_left,?_⟩
  intro i j y Y Li Lj
  have E : y∈G i j := mem_iInter.mp (mem_iInter.mp Y.1.2 i) j
  rcases E with L'|A'
  · exact (L' ⟨Li,Lj⟩).elim
  · rcases (interior_subset A' : y∈A i j) with B'|J
    · exact (B' Y.2).elim
    · exact J

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finitely_many_true_buffered_rooms_get_one_open_overlap_domain_from_local_agreement_over_the_selected_cut

