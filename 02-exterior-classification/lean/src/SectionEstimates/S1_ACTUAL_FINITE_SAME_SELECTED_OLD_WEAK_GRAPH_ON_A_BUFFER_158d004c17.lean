import TOD4_TOD5_S1_ACTUAL_FINITELY_MANY_TRUE_BUFFERED_ROOMS_GLUE_ON_ONE_OPEN_DOMAIN_FROM_AGREEMENT_GERMS_OVER_THE_ORIGINAL_CUT
import TOD4_TOD5_S1_ACTUAL_TRUE_COMPATIBLE_VISIBLE_HEIGHT_ROOMS_GLUE_ONE_COMPACT_LABELLED_GRAPH_OVER_THEIR_OWN_BASE_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Compatible local contacts at the original retained cut
produce a single compact embedded weak graph on the genuine
relative closed visible base of a smaller common compact
buffer. The buffer lies strictly inside the original finite
native charts used to identify the labels. -/
theorem actualS1_finite_true_selected_old_cut_contact_germs_construct_one_compact_embedded_weak_graph_on_a_common_buffer
    {Q X ι : Type*} [TopologicalSpace Q] [T2Space Q] [LocallyCompactSpace Q]
    [TopologicalSpace X] [T2Space X] [Finite ι]
    (K D : Set Q) (Kc : IsCompact K) (KD : K⊆closure D)
    (L : ι→Set Q) (Lc : ∀ i,IsClosed (L i)) (cov : K⊆⋃ i,interior (L i))
    (p : X→Q) (γ : ι→Q→X)
    (γC : ∀ i,ContinuousOn (γ i) (closure D∩interior (L i)))
    (read : ∀ i,∀ q∈closure D,q∈interior (L i)→p (γ i q)=q)
    (germ : ∀ i j,∀ q∈K,q∈L i→q∈L j→
      ∀ᶠ y in 𝓝 q,y∈closure D→γ i y=γ j y) :
    ∃ A : Set Q,IsCompact A ∧ K⊆interior A ∧ A⊆⋃ i,interior (L i) ∧
      let B := A∩closure D
      K⊆B ∧
      ∃ F : B→X,Topology.IsClosedEmbedding F ∧ IsCompact (range F) ∧
        (∀ q,p (F q)=q.val) ∧ ∀ i,∀ q : B,q.val∈interior (L i)→F q=γ i q.val := by
  obtain ⟨N,No,KN,NC,eq⟩ :=
    actualS1_finitely_many_true_buffered_rooms_get_one_open_overlap_domain_from_local_agreement_over_the_selected_cut
      K (closure D) L Lc cov γ germ
  choose C Cc pC CN using fun p : K=>exists_compact_subset No (KN p.property)
  classical
  obtain ⟨J,cover⟩ := Kc.elim_finite_subcover (fun q=>interior (C q)) (fun _=>isOpen_interior)
    (fun q Q=>mem_iUnion.mpr ⟨⟨q,Q⟩,pC ⟨q,Q⟩⟩)
  let A := ⋃ p : {p : K // p∈J},C p.val
  have Ac : IsCompact A := isCompact_iUnion (fun p : {p : K // p∈J}=>Cc p.val)
  have KA : K⊆interior A := by
    intro q Q
    obtain ⟨p,P⟩ := mem_iUnion.mp (cover Q)
    obtain ⟨Pj,V⟩ := mem_iUnion.mp P
    have C' : C p⊆A := subset_iUnion (fun p : {p : K // p∈J}=>C p.val) ⟨p,Pj⟩
    exact interior_mono C' V
  have AN : A⊆N := by
    intro q Q
    obtain ⟨p,P⟩ := mem_iUnion.mp Q
    exact CN p.val P
  let B := A∩closure D
  have BC : IsCompact B := Ac.inter_right isClosed_closure
  have KB : K⊆B := fun q Q=>⟨interior_subset (KA Q),KD Q⟩
  refine ⟨A,Ac,KA,AN.trans NC,KB,?_⟩
  apply actualS1_true_compatible_visible_height_sections_glue_one_compact_original_labelled_graph
    p B BC (fun i=>interior (L i)) (fun _=>isOpen_interior) (fun q Q=>NC (AN Q.1)) γ
  · exact fun i=>(γC i).mono (fun _ Q=>⟨Q.1.2,Q.2⟩)
  · intro i j q Q Vi Vj
    exact eq i j q ⟨AN Q.1,Q.2⟩ (interior_subset Vi) (interior_subset Vj)
  · exact fun i q Q=> read i q Q.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finite_true_selected_old_cut_contact_germs_construct_one_compact_embedded_weak_graph_on_a_common_buffer

