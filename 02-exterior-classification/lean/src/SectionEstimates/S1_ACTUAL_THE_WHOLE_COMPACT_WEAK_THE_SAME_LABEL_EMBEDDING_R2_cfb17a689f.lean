import TOD4_TOD5_S1_ACTUAL_ORIGINAL_LABELLED_WEAK_SUPPORT_IS_CLOSED_COMPACT_AND_READS_THE_OLD_CUT_R2
import TOD4_TOD5_S1_ACTUAL_FINITE_SAME_SELECTED_OLD_CUT_CONTACT_GERMS_PRODUCE_ONE_COMPACT_EMBEDDED_WEAK_GRAPH_ON_A_BUFFER

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- In the same first carrier, a continuous weak contact extends
its labelled closed support from the positive visible gap to
the entire relative closed screen, including an actual collapsed
corner. No limiting ambient event is assigned a new label. -/
theorem actualS1_whole_visible_weak_graph_stays_in_the_same_labelled_closed_support_by_true_gap_density
    {L X Y : Type*} [TopologicalSpace L] [TopologicalSpace X] [TopologicalSpace Y]
    (K A : Set L) (Ac : IsClosed A) (f : K→X) (FE : IsClosedEmbedding f)
    (B D : Set Y) (DB : D⊆B) (BD : B⊆closure D)
    (γ : Y→X) (GC : ContinuousOn γ B)
    (G : MapsTo γ D (f '' (Subtype.val ⁻¹' A))) :
    MapsTo γ B (f '' (Subtype.val ⁻¹' A)) := by
  intro y YB
  let R := f '' (Subtype.val ⁻¹' A)
  have RC : IsClosed R := FE.isClosedMap _ (Ac.preimage continuous_subtype_val)
  let G' := γ∘(Subtype.val : B→Y)
  have G'C : Continuous G' := continuousOn_iff_continuous_domRestrict.mp GC
  have C : IsClosed (G' ⁻¹' R) := RC.preimage G'C
  have C' : Subtype.val ⁻¹' D⊆G' ⁻¹' R := fun q Q=>G Q
  let q : B := ⟨y,YB⟩
  have D' : q∈closure (Subtype.val ⁻¹' D) := by
    apply mem_closure_iff_nhds.mpr
    intro V VN
    rw [nhds_subtype_eq_comap] at VN
    obtain ⟨U,UN,E⟩ := mem_comap.mp VN
    obtain ⟨z,Z,T⟩ := mem_closure_iff_nhds.mp (BD YB) U UN
    exact ⟨⟨z,DB T⟩,E Z,T⟩
  exact (closure_minimal C' C D' : γ y∈R)

/-- The compact weak graph comes from an actual subset of the
original label carrier. Its recovered embedding is exactly
the restriction of the first copy, which is the label-bearing
input for the second sign-temporal construction. -/
theorem actualS1_compact_weak_graph_inside_the_first_copy_is_recovered_as_one_original_label_embedding
    {L X : Type*} [TopologicalSpace L] [TopologicalSpace X] [T2Space X]
    (K A : Set L) (f : K→X) (FE : IsClosedEmbedding f)
    (Γ : Set X) (Γc : IsCompact Γ) (ΓA : Γ⊆f '' (Subtype.val ⁻¹' A)) :
    ∃ (K' : Set L) (J : K'→K) (i : K'→X),
      K'⊆A ∧ IsCompact K' ∧ IsClosedEmbedding i ∧ range i=Γ ∧
      (∀ k : K',(J k).val=k.val) ∧ i=f∘J := by
  classical
  have exist (z : Γ) : ∃ k : K,k.val∈A∧f k=z.val := ΓA z.property
  choose j JA fj using exist
  have jC : Continuous j := by
    apply FE.isEmbedding.isInducing.continuous_iff.mpr
    have E : f∘j=(Subtype.val : Γ→X) := funext fj
    rw [E]
    exact continuous_subtype_val
  let K' := range ((Subtype.val : K→L)∘j)
  have sub : K'⊆K := by rintro _ ⟨z,rfl⟩; exact (j z).property
  let J (k : K') : K := ⟨k.val,sub k.property⟩
  let i := f∘J
  have JC : Continuous J := continuous_subtype_val.subtype_mk _
  have iC : Continuous i := FE.continuous.comp JC
  have iI : Injective i := by
    intro p q E
    apply Subtype.ext
    exact congrArg (fun z : K=>z.val) (FE.isEmbedding.injective E)
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp Γc
  have KC : IsCompact K' := isCompact_range (continuous_subtype_val.comp jC)
  let _ : CompactSpace K' := isCompact_iff_compactSpace.mp KC
  refine ⟨K',J,i,?_,KC,iC.isClosedEmbedding iI,?_,fun _=>rfl,rfl⟩
  · rintro _ ⟨z,rfl⟩
    exact JA z
  · ext z
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨Z,K₀⟩ := k.property
      have E : J k=j Z := Subtype.ext K₀.symm
      change f (J k)∈Γ
      rw [E,fj]
      exact Z.property
    · intro Z
      let z' : Γ := ⟨z,Z⟩
      let k : K' := ⟨(j z').val,mem_range_self z'⟩
      refine ⟨k,?_⟩
      have E : J k=j z' := Subtype.ext rfl
      change f (J k)=z
      rw [E,fj]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_whole_visible_weak_graph_stays_in_the_same_labelled_closed_support_by_true_gap_density
#print axioms EMClassification.Tod4.actualS1_compact_weak_graph_inside_the_first_copy_is_recovered_as_one_original_label_embedding

