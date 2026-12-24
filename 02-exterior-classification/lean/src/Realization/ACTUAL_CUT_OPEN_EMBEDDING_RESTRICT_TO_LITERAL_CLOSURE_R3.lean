import TOD2_REALIZATION_ACTUAL_OPEN_EMBEDDING_RANGE_HOMEOMORPH_R3

/-! Restrict a real open chart to the preimage of the literal
ambient closure. No artificial extension of its physical points. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 880000
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem original_actual_open_embedding_restricts_to_exact_preimage
    (f:X→Y) (F:IsOpenEmbedding f) (D:Set Y) :
    IsOpenEmbedding (fun x:f ⁻¹' D=>(⟨f x.val,x.property⟩:D)) := by
  let w:=fun x:f ⁻¹' D=>(⟨f x.val,x.property⟩:D)
  change IsOpenEmbedding w
  have A : (Subtype.val:D→Y)∘w=f∘(Subtype.val:(f ⁻¹' D)→X):=rfl
  have E : IsEmbedding ((Subtype.val:D→Y)∘w) := by
    rw [A]
    exact F.isEmbedding.comp IsEmbedding.subtypeVal
  have sv : IsEmbedding (Subtype.val : D→Y):=IsEmbedding.subtypeVal
  have wE : IsEmbedding w := sv.of_comp_iff.mp E
  have R : range w=(Subtype.val:D→Y) ⁻¹' range f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact mem_range_self x.val
    · rintro ⟨x,h⟩
      have h₀ : x∈f ⁻¹' D:=(congrArg (fun z:Y=>z∈D) h).mpr y.property
      exact ⟨⟨x,h₀⟩,Subtype.ext h⟩
  refine ⟨wE,?_⟩
  rw [R]
  exact F.isOpen_range.preimage continuous_subtype_val

theorem original_actual_open_embedding_of_exact_relative_open_image
    (f:X→Y) (F:IsEmbedding f) (D:Set Y) (A:∀x,f x∈D)
    (U:Set Y) (O:IsOpen U) (R:range f=D∩U) :
    IsOpenEmbedding (fun x=>(⟨f x,A x⟩:D)) := by
  let w:=fun x=>(⟨f x,A x⟩:D)
  change IsOpenEmbedding w
  have E : IsEmbedding ((Subtype.val:D→Y)∘w):=F
  have sv : IsEmbedding (Subtype.val : D→Y):=IsEmbedding.subtypeVal
  refine ⟨sv.of_comp_iff.mp E,?_⟩
  have R' : range w=(Subtype.val:D→Y) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (show f x∈D∩U from R ▸ mem_range_self x).2
    · intro Y₀
      obtain ⟨x,H⟩ := (show y.val∈range f from R.symm ▸ ⟨y.property,Y₀⟩)
      exact ⟨x,Subtype.ext H⟩
  rw [R']
  exact O.preimage continuous_subtype_val

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_open_embedding_restricts_to_exact_preimage
#print axioms EMClassification.ConverseGlue.original_actual_open_embedding_of_exact_relative_open_image
