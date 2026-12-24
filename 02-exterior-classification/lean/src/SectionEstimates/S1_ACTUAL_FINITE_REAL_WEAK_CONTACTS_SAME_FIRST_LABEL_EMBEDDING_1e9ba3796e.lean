import TOD4_TOD5_S1_ACTUAL_THE_WHOLE_COMPACT_WEAK_GRAPH_RETURNS_TO_ITS_ORIGINAL_SUPPORT_WITH_THE_SAME_LABEL_EMBEDDING_R2
import TOD4_TOD5_S1_ACTUAL_FINITE_SAME_SELECTED_OLD_CUT_CONTACT_GERMS_PRODUCE_ONE_COMPACT_EMBEDDED_WEAK_GRAPH_ON_A_BUFFER

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 1800000 in
/-- The true finite overlapping weak products glue into one
compact weak graph, still exactly a subset of the first
carrier's original label embedding. This combines—not just
juxtaposes—the actual weak graph gluing and the labelled
support needed for the second sign-excluding time. -/
theorem actualS1_true_finite_weak_contacts_build_one_compact_graph_with_ordinary_and_corner_support_in_the_same_first_label_embedding
    {L X Y ι : Type*} [TopologicalSpace L] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [Finite ι]
    (K A : Set L) (f : K→X) (FE : IsClosedEmbedding f) (AC : IsClosed A)
    (C D : Set Y) (CC : IsCompact C) (CD : C⊆closure D)
    (B : ι→Set Y) (BC : ∀ j,IsClosed (B j)) (Bcov : C⊆⋃ j,interior (B j))
    (p : X→Y) (γ : ι→Y→X)
    (γC : ∀ j,ContinuousOn (γ j) (closure D∩interior (B j)))
    (read : ∀ j,∀ q∈closure D,q∈interior (B j)→p (γ j q)=q)
    (germ : ∀ j j',∀ q∈C,q∈B j→q∈B j'→
      ∀ᶠ y in 𝓝 q,y∈closure D→γ j y=γ j' y)
    (positive : ∀ j,MapsTo (γ j) (D∩interior (B j)) (f '' (Subtype.val ⁻¹' A))) :
    ∃ U : Set Y,IsCompact U∧C⊆interior U∧U⊆⋃ j,interior (B j)∧
      let V := U∩closure D
      C⊆V ∧ ∃ G : V→X,IsClosedEmbedding G∧IsCompact (range G) ∧
        (∀ q,p (G q)=q.val)∧ (∀ j,∀ q : V,q.val∈ interior (B j)→G q=γ j q.val) ∧
        ∃ (K' : Set L) (J : K'→K) (i : K'→X),K'⊆A∧IsCompact K'∧
          IsClosedEmbedding i∧range i=range G∧(∀ k : K',(J k).val=k.val)∧i=f∘J := by
  obtain ⟨U,UC,CU,Ub,CV,G,GE,GC,readG,same⟩ :=
    actualS1_finite_true_selected_old_cut_contact_germs_construct_one_compact_embedded_weak_graph_on_a_common_buffer
      C D CC CD B BC Bcov p γ γC read germ
  let R := f '' (Subtype.val ⁻¹' A)
  have Q (j : ι) : MapsTo (γ j) (closure D∩interior (B j)) R := by
    have den : closure D∩interior (B j)⊆closure (D∩interior (B j)) := by
      rintro y ⟨Y,W⟩
      apply mem_closure_iff_nhds.mpr
      intro U U₀
      obtain ⟨z,Z,V⟩ := mem_closure_iff_nhds.mp Y (U∩interior (B j))
        (inter_mem U₀ (isOpen_interior.mem_nhds W))
      exact ⟨z,Z.1,⟨V,Z.2⟩⟩
    exact actualS1_whole_visible_weak_graph_stays_in_the_same_labelled_closed_support_by_true_gap_density
      K A AC f FE (closure D∩interior (B j)) (D∩interior (B j))
      (inter_subset_inter subset_closure Subset.rfl) den (γ j) (γC j) (positive j)
  have GR : range G⊆R := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨j,J⟩ := mem_iUnion.mp (Ub x.property.1)
    rw [same j x J]
    exact Q j ⟨x.property.2,J⟩
  obtain ⟨K',J,i,K'A,K'C,iE,iR,JI,iF⟩ :=
    actualS1_compact_weak_graph_inside_the_first_copy_is_recovered_as_one_original_label_embedding
      K A f FE (range G) GC GR
  exact ⟨U,UC,CU,Ub,CV,G,GE,GC,readG,same,K',J,i,K'A,K'C,iE,iR,JI,iF⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_finite_weak_contacts_build_one_compact_graph_with_ordinary_and_corner_support_in_the_same_first_label_embedding

