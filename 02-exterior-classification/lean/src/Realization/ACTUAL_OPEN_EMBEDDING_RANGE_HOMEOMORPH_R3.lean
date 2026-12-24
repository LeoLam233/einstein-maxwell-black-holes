import TOD2_REALIZATION_ACTUAL_GLUE_NATIVE_INVERSE_ON_WHOLE_TRUE_RANGE_R3

/-! The unchanged underlying range homeomorphism of the true installed exterior. -/
namespace EMClassification.ConverseGlue
open Set Function TopologicalSpace Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 875000
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]

def originalActualOpenEmbeddingRangeHomeomorph (f:X→Y) (h:IsOpenEmbedding f) : X≃ₜrange f := by
  let e:=Equiv.ofInjective f h.injective
  refine ⟨e,h.continuous.subtype_mk _,?_⟩
  apply (h.isEmbedding.isInducing.continuous_iff).mpr
  change Continuous (f ∘ (fun y:range f=>e.symm y))
  have R : (f ∘ (fun y:range f=>e.symm y))=Subtype.val := funext (fun y=>congrArg Subtype.val (e.apply_symm_apply y))
  rw [R]
  exact continuous_subtype_val

theorem original_actual_open_embedding_range_homeo_reads_physically
    (f:X→Y) (h:IsOpenEmbedding f) (x:X) :
    (originalActualOpenEmbeddingRangeHomeomorph f h x).val=f x := rfl

end
end EMClassification.ConverseGlue

#print axioms EMClassification.ConverseGlue.original_actual_open_embedding_range_homeo_reads_physically
