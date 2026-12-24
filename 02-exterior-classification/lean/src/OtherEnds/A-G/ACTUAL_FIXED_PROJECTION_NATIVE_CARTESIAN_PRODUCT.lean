import TOD6_OTHER_END_ACTUAL_FIXED_ORTHOGONAL_PROJECTION_SURJECTIVE
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ SpaceModel = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Produce one fixed genuine Cartesian product for an oblique
axis and its exact orthogonal projection. Every local physical
outer sheet can use this same parametrization; in particular the
pressure derivative is evaluated on the actual axis (0,1). -/
theorem other_end_actual_fixed_projection_has_native_cartesian_product
    (e : SpaceModel) (he : e ≠ 0) :
    ∃ (P : SpaceModel →L[ℝ] LabelPlane) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel),
      Surjective P ∧ (∀ v, ‖P v‖ ≤ ‖v‖) ∧
      (∀ v, P v = 0 ↔ v ∈ ℝ ∙ e) ∧
      (∀ z, P (E z) = z.1) ∧ E (0,1) = e := by
  let K := (ℝ ∙ e : Submodule ℝ SpaceModel)ᗮ
  have hK : Module.finrank ℝ K = 2 := Submodule.finrank_orthogonal_span_singleton he
  let i : K ≃ₗᵢ[ℝ] LabelPlane := by
    change K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)
    exact hK ▸ (stdOrthonormalBasis ℝ K).repr
  let P := i.toLinearIsometry.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  let S := K.subtypeL.comp i.symm.toLinearIsometry.toContinuousLinearMap
  have hS (y : LabelPlane) : P (S y) = y := by
    change i (K.orthogonalProjectionOnto (i.symm y).val) = y
    rw [K.orthogonalProjectionOnto_mem_subspace_eq_self,i.apply_symm_apply]
  have hSur : Surjective P := fun y => ⟨S y,hS y⟩
  have hP (v : SpaceModel) : ‖P v‖ ≤ ‖v‖ := by
    change ‖i (K.orthogonalProjectionOnto v)‖ ≤ ‖v‖
    rw [i.norm_map]
    exact K.norm_orthogonalProjectionOnto_apply_le v
  have hKer (v : SpaceModel) : P v = 0 ↔ v ∈ ℝ ∙ e := by
    change i (K.orthogonalProjectionOnto v) = 0 ↔ _
    rw [←i.map_zero,i.injective.eq_iff]
    change v ∈ K.orthogonalProjectionOnto.ker ↔ _
    rw [K.ker_orthogonalProjectionOnto]
    change v ∈ (ℝ ∙ e : Submodule ℝ SpaceModel)ᗮᗮ ↔ _
    rw [Submodule.orthogonal_orthogonal]
  have hPe : P e = 0 := (hKer e).mpr (Submodule.mem_span_singleton_self e)
  let D : (LabelPlane × ℝ) →L[ℝ] SpaceModel :=
      S.comp (ContinuousLinearMap.fst ℝ LabelPlane ℝ) +
      (ContinuousLinearMap.snd ℝ LabelPlane ℝ).smulRight e
  have hD (z : LabelPlane × ℝ) : D z = S z.1+z.2 • e := rfl
  have hPD (z : LabelPlane × ℝ) : P (D z) = z.1 := by
    rw [hD,map_add,hS,map_smul,hPe,smul_zero,add_zero]
  have hinj : Injective D := by
    intro x y h
    have h₁ : x.1 = y.1 := (hPD x).symm.trans ((congrArg P h).trans (hPD y))
    rw [hD,hD,h₁] at h
    have h₂ : x.2 • e = y.2 • e := add_left_cancel h
    exact Prod.ext h₁ (smul_left_injective ℝ he h₂)
  have hOnto : Surjective D := by
    intro x
    have h0 : P (x-S (P x)) = 0 := by rw [map_sub,hS,sub_self]
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((hKer _).mp h0)
    refine ⟨(P x,a),?_⟩
    rw [hD]
    change S (P x)+a • e = x
    rw [ha]
    abel
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨hinj,hOnto⟩).toContinuousLinearEquiv
  refine ⟨P,E,hSur,hP,hKer,hPD,?_⟩
  change D (0,1) = _
  simp [hD]

end
end EMClassification
#print axioms EMClassification.other_end_actual_fixed_projection_has_native_cartesian_product

