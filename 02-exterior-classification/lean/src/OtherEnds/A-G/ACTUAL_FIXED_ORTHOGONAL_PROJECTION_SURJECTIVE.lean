import TOD6_OTHER_END_NORMALIZED_ESCAPE_SAME_PROJECTION_R2
import NULL_AREA_RESTRICTED_LABEL_JET_R3
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ SpaceModel = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The same fixed oblique projection is used for every escaping label.
Its kernel is precisely the chosen Cartesian radial axis. -/
theorem other_end_fixed_orthogonal_projection_surjective_with_exact_axis
    (e : SpaceModel) (he : e ≠ 0) :
    ∃ P : SpaceModel →L[ℝ] LabelPlane, Surjective P ∧ (∀ v, ‖P v‖ ≤ ‖v‖) ∧
      ∀ v, P v = 0 ↔ v ∈ ℝ ∙ e := by
  let J : Submodule ℝ SpaceModel := ℝ ∙ e
  let K := Jᗮ
  have hK : Module.finrank ℝ K = 2 := Submodule.finrank_orthogonal_span_singleton he
  let i : K ≃ₗᵢ[ℝ] LabelPlane := by
    change K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)
    exact hK ▸ (stdOrthonormalBasis ℝ K).repr
  let P := i.toLinearIsometry.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  refine ⟨P,?_,fun v => ?_,fun v => ?_⟩
  · intro y
    refine ⟨(i.symm y).val,?_⟩
    change i (K.orthogonalProjectionOnto (i.symm y).val) = y
    rw [K.orthogonalProjectionOnto_mem_subspace_eq_self,i.apply_symm_apply]
  · change ‖i (K.orthogonalProjectionOnto v)‖ ≤ ‖v‖
    rw [i.norm_map]
    exact K.norm_orthogonalProjectionOnto_apply_le v
  · change i (K.orthogonalProjectionOnto v) = 0 ↔ v ∈ J
    rw [←i.map_zero,i.injective.eq_iff]
    change v ∈ K.orthogonalProjectionOnto.ker ↔ v ∈ J
    rw [K.ker_orthogonalProjectionOnto]
    change v ∈ Jᗮᗮ ↔ v ∈ J
    rw [Submodule.orthogonal_orthogonal]

end
end EMClassification
#print axioms EMClassification.other_end_fixed_orthogonal_projection_surjective_with_exact_axis

