import TOD6_OTHER_END_ACTUAL_WRITTEN_STATIONARY_SWEEP_SPACELIKE_R4
open Set Filter Function
namespace EMClassification
noncomputable section

/-- Normalize the same raised fixed Euclidean covector in the original
positive cut metric and transfer the strict lapse margin without a loss. -/
theorem other_end_actual_fixed_plane_covector_gives_exact_unit_normal
    (G : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ)
    (hG : ∀ u v, G u v = G v u) (hPos : ∀ u ≠ 0, 0 < G u u)
    (v Y dual : SpaceModel) (N : ℝ) (hv : v ≠ 0)
    (hDual : ∀ w, G dual w = inner ℝ v w)
    (hMargin : |N| * Real.sqrt (inner ℝ v dual) < inner ℝ Y v) :
    ∃ ν : SpaceModel, G ν ν = 1 ∧ |N| < G Y ν ∧
      ∀ w : (innerSL ℝ v).ker, G ν w.val = 0 := by
  have hD : dual ≠ 0 := by
    intro h
    have hz := hDual v
    rw [h,map_zero,LinearMap.zero_apply,real_inner_self_eq_norm_sq] at hz
    have hp := norm_pos_iff.mpr hv
    nlinarith [mul_pos hp hp]
  let k := Real.sqrt (inner ℝ v dual)
  have hq : 0 < inner ℝ v dual := hDual dual ▸ hPos dual hD
  have hk : 0 < k := Real.sqrt_pos.2 hq
  have hk₂ : k ^ 2 = inner ℝ v dual := Real.sq_sqrt hq.le
  refine ⟨k⁻¹ • dual,?_,?_,?_⟩
  · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hDual]
    rw [←hk₂]
    field_simp
  · rw [hG Y, map_smul, LinearMap.smul_apply, smul_eq_mul,hDual,real_inner_comm Y,←div_eq_inv_mul]
    exact (lt_div_iff₀ hk).mpr hMargin
  · intro w
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hDual]
    have hzero : inner ℝ v w.val = 0 := w.property
    rw [hzero,mul_zero]

end
end EMClassification
#print axioms EMClassification.other_end_actual_fixed_plane_covector_gives_exact_unit_normal
