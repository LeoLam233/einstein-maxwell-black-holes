import TOD4_TOD5_S1_ACTUAL_THE_WHOLE_COMPACT_WEAK_GRAPH_RETURNS_TO_ITS_ORIGINAL_SUPPORT_WITH_THE_SAME_LABEL_EMBEDDING_R2

namespace EMClassification.Tod4
open Set Function Topology
noncomputable section

/-- For the finite weak-chart gluing use the actual copied short
source, not an arbitrarily extended quotient on the ambient
manifold. Restricting the original closed label embedding to that
source is still relatively closed and has exactly the same
original canonical support there. -/
theorem actualS1_original_closed_label_embedding_restricts_to_the_genuine_short_source_with_the_same_original_support
    {L X : Type*} [TopologicalSpace L] [TopologicalSpace X]
    (K : Set L) (f : K→X) (FE : IsClosedEmbedding f) (U : Set X) :
    ∃ (K' : Set L) (j : K'→K) (i : K'→U),
      K'⊆K∧(∀ z : K',(j z).val=z.val) ∧
      (∀ z : K',(i z).val=f (j z)) ∧ IsClosedEmbedding i∧
      ∀ A : Set L, i '' (Subtype.val ⁻¹' A)=
        (Subtype.val : U→X) ⁻¹' (f '' (Subtype.val ⁻¹' A)) := by
  classical
  let K' : Set L := (Subtype.val : K→L) '' (f ⁻¹' U)
  have subset : K'⊆K := by rintro _ ⟨z,_,rfl⟩; exact z.property
  let j (x : K') : K := ⟨x.val,subset x.property⟩
  have membership (x : K') : f (j x)∈U := by
    obtain ⟨z,Z,E⟩ := x.property
    have ez : z=j x := Subtype.ext E
    exact ez ▸ Z
  let i (x : K') : U := ⟨f (j x),membership x⟩
  have jE : IsEmbedding j := by
    apply (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : K→L)).of_comp_iff.mp
    exact IsEmbedding.subtypeVal
  have iE : IsEmbedding i := by
    apply (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : U→X)).of_comp_iff.mp
    exact FE.isEmbedding.comp jE
  have same (A : Set L) :
      i '' (Subtype.val ⁻¹' A)=(Subtype.val : U→X) ⁻¹' (f '' (Subtype.val ⁻¹' A)) := by
    ext x
    constructor
    · rintro ⟨z,Z,rfl⟩
      exact ⟨j z,Z,rfl⟩
    · rintro ⟨z,Z,E⟩
      have zU : z∈f ⁻¹' U := by change f z∈U; rw [E]; exact x.property
      let q : K' := ⟨z.val,⟨z,zU,rfl⟩⟩
      exact ⟨q,Z,Subtype.ext E⟩
  have ran : range i=(Subtype.val : U→X) ⁻¹' range f := by
    simpa only [preimage_univ,image_univ] using same univ
  refine ⟨K',j,i,subset,fun _=>rfl,fun _=>rfl,⟨iE,?_⟩,same⟩
  exact ran.symm ▸ FE.isClosed_range.preimage continuous_subtype_val

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_closed_label_embedding_restricts_to_the_genuine_short_source_with_the_same_original_support
