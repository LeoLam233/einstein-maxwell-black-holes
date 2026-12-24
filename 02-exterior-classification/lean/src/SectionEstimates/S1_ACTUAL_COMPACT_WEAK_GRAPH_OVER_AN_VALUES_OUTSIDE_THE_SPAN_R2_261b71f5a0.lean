import TOD4_TOD5_S1_ACTUAL_FINITE_REAL_WEAK_CONTACTS_BUILD_A_COMPACT_GRAPH_IN_THE_SAME_FIRST_LABEL_EMBEDDING

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 2800000 in
/-- The locally compact base can be a true open span in the actual
short quotient. The final compact graph still reads the original
quotient through the inclusion of the span. No value of the
actual short map is redefined to lie in the partial span. -/
theorem actualS1_finite_weak_graph_over_a_real_base_span_retains_the_original_label_embedding_and_the_actual_quotient_map
    {L X Y Z ι : Type*} [TopologicalSpace L] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [Finite ι]
    (K A : Set L) (f : K→X) (FE : IsClosedEmbedding f) (AC : IsClosed A)
    (C D : Set Y) (CC : IsCompact C) (CD : C⊆closure D)
    (B : ι→Set Y) (BC : ∀ j,IsClosed (B j)) (Bcov : C⊆⋃ j,interior (B j))
    (p : X→Z) (e : Y→Z) (eI : Injective e) (γ : ι→Y→X)
    (γC : ∀ j,ContinuousOn (γ j) (closure D∩interior (B j)))
    (read : ∀ j,∀ q∈closure D,q∈interior (B j)→p (γ j q)=e q)
    (germ : ∀ j j',∀ q∈C,q∈B j→q∈B j'→
      ∀ᶠ y in 𝓝 q,y∈closure D→γ j y=γ j' y)
    (positive : ∀ j,MapsTo (γ j) (D∩interior (B j)) (f '' (Subtype.val ⁻¹' A))) :
    ∃ W : Set Y,IsCompact W∧C⊆interior W∧W⊆⋃ j,interior (B j)∧
      let V := W∩closure D
      C⊆V ∧ ∃ G : V→X,IsClosedEmbedding G∧IsCompact (range G)∧
        (∀ q,p (G q)=e q.val)∧(∀ j,∀ q : V,q.val∈interior (B j)→G q=γ j q.val)∧
        ∃ (K' : Set L) (J : K'→K) (i : K'→X),K'⊆A∧IsCompact K'∧
          IsClosedEmbedding i∧range i=range G∧(∀ z : K',(J z).val=z.val)∧i=f∘J := by
  let jγ (j : ι) (q : Y) := (γ j q,q)
  have jC (j : ι) : ContinuousOn (jγ j) (closure D∩interior (B j)) :=
    (γC j).prodMk continuous_id.continuousOn
  have jG (i j : ι) (q : Y) (Q : q∈C) (I : q∈B i) (J : q∈B j) :
      ∀ᶠ y in 𝓝 q,y∈closure D→jγ i y=jγ j y :=
    (germ i j q Q I J).mono fun y E Y=>Prod.ext (E Y) rfl
  obtain ⟨W,WC,CI,WB,CV,H,HE,_,_,HG⟩ :=
    actualS1_finite_true_selected_old_cut_contact_germs_construct_one_compact_embedded_weak_graph_on_a_common_buffer
      C D CC CD B BC Bcov Prod.snd jγ jC (fun _ _ _ _=>rfl) jG
  let V := W∩closure D
  let G : V→X := Prod.fst∘H
  have GC : Continuous G := continuous_fst.comp HE.continuous
  have Gγ (i : ι) (q : V) (Q : q.val∈interior (B i)) :
      G q=γ i q.val := congrArg Prod.fst (HG i q Q)
  have Gp (q : V) : p (G q)=e q.val := by
    obtain ⟨i,I⟩ := mem_iUnion.mp (WB q.property.1)
    rw [Gγ i q I]
    exact read i q.val q.property.2 I
  have Gi : Injective G := by
    intro x y E
    apply Subtype.ext
    exact eI ((Gp x).symm.trans ((congrArg p E).trans (Gp y)))
  let _ : CompactSpace V := isCompact_iff_compactSpace.mp (WC.inter_right isClosed_closure)
  have GE : IsClosedEmbedding G := GC.isClosedEmbedding Gi
  have GR : IsCompact (range G) := isCompact_range GC
  let Q := f '' (Subtype.val ⁻¹' A)
  have Gs (i : ι) : MapsTo (γ i) (closure D∩interior (B i)) Q := by
    exact actualS1_whole_visible_weak_graph_stays_in_the_same_labelled_closed_support_by_true_gap_density
      K A AC f FE (closure D∩interior (B i)) (D∩interior (B i))
      (inter_subset_inter subset_closure (fun _ X=>X))
      (fun x X=>by
        apply mem_closure_iff_nhds.mpr
        intro O O₀
        obtain ⟨y,Y,V⟩ := mem_closure_iff_nhds.mp X.1 _
          (inter_mem O₀ (isOpen_interior.mem_nhds X.2))
        exact ⟨y,Y.1,⟨V,Y.2⟩⟩)
      (γ i) (γC i) (positive i)
  have RG : range G⊆Q := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨i,I⟩ := mem_iUnion.mp (WB q.property.1)
    rw [Gγ i q I]
    exact Gs i ⟨q.property.2,I⟩
  exact ⟨W,WC,CI,WB,CV,G,GE,GR,Gp,Gγ,
    actualS1_compact_weak_graph_inside_the_first_copy_is_recovered_as_one_original_label_embedding
      K A f FE (range G) GR RG⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finite_weak_graph_over_a_real_base_span_retains_the_original_label_embedding_and_the_actual_quotient_map
