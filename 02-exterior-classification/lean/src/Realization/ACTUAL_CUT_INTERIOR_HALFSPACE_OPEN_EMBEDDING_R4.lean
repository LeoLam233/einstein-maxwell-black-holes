import TOD2_REALIZATION_ACTUAL_CUT_HALFSPACE_PRODUCT_MODEL_R2

/-! Ordinary interior three-dimensional charts are genuine open
half-space charts via the same positive radial variable. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def originalInteriorRealToClosedRadial (s:ℝ) : Ici (0:ℝ) :=
  ⟨Real.exp s,(Real.exp_pos s).le⟩

theorem original_interior_exp_is_open_embedding_into_closed_radial :
    IsOpenEmbedding originalInteriorRealToClosedRadial := by
  let f:=originalInteriorRealToClosedRadial
  let p:ℝ≃ₜIoi (0:ℝ):={
    toFun:=fun x=>⟨Real.exp x,Real.exp_pos x⟩
    invFun:=fun y=>Real.log y.val
    left_inv:=Real.log_exp
    right_inv:=fun y=>Subtype.ext (Real.exp_log y.property)
    continuous_toFun:=Real.continuous_exp.subtype_mk _
    continuous_invFun:=by
      apply continuous_iff_continuousAt.mpr
      intro y
      let g:Ioi (0:ℝ)→ℝ:=Subtype.val
      have C:ContinuousAt Real.log (g y):=Real.continuousAt_log (ne_of_gt y.property)
      have D:ContinuousAt g y:=continuous_subtype_val.continuousAt
      exact C.comp D }
  have E : IsEmbedding f := by
    have R : (Subtype.val : Ici (0:ℝ)→ℝ)∘f=(Subtype.val:Ioi (0:ℝ)→ℝ)∘p:=rfl
    have a : IsEmbedding ((Subtype.val : Ici (0:ℝ)→ℝ)∘f) := by
      rw [R]
      exact IsEmbedding.subtypeVal.comp p.isEmbedding
    have sv : IsEmbedding (Subtype.val : Ici (0:ℝ)→ℝ):=IsEmbedding.subtypeVal
    exact sv.of_comp_iff.mp a
  refine ⟨E,?_⟩
  have rangef : range f={x:Ici (0:ℝ)|0<x.val}:=by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact Real.exp_pos s
    · intro X
      exact ⟨Real.log x.val,Subtype.ext (Real.exp_log X)⟩
  rw [rangef]
  exact isOpen_lt continuous_const continuous_subtype_val

def originalInteriorEuclideanToClosedHalfspace : SpaceModel→EuclideanHalfSpace 3 :=
  actualCutHalfspaceProductHomeomorph ∘ (Prod.map originalInteriorRealToClosedRadial id) ∘ actualThreeSpaceSplitCLE.symm

theorem original_interior_Euclidean_is_open_embedding_into_same_halfspace :
    IsOpenEmbedding originalInteriorEuclideanToClosedHalfspace := by
  have F : IsOpenEmbedding (Prod.map originalInteriorRealToClosedRadial (id:ℝ×ℝ→ℝ×ℝ)) :=
    original_interior_exp_is_open_embedding_into_closed_radial.prodMap IsOpenEmbedding.id
  exact actualCutHalfspaceProductHomeomorph.isOpenEmbedding.comp
    (F.comp actualThreeSpaceSplitCLE.symm.toHomeomorph.isOpenEmbedding)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_interior_exp_is_open_embedding_into_closed_radial
#print axioms EMClassification.ConverseGlue.original_interior_Euclidean_is_open_embedding_into_same_halfspace
