import DOC_ACTUAL_NULL_ENERGY_CORE_R2

open Matrix
open scoped BigOperators Matrix
namespace EMClassification
noncomputable section

theorem horizon_emStress_shadow_on_tangent (g F : Cov2) (z : SpaceTimeModel)
    (k v : Ix4 → ℝ) (hOrth : k ⬝ᵥ (g z *ᵥ v) = 0) :
    k ⬝ᵥ (Matrix.of (emStress g F z) *ᵥ v) =
      ((F z)ᵀ *ᵥ k) ⬝ᵥ ((g z)⁻¹ *ᵥ ((F z)ᵀ *ᵥ v)) := by
  rw [emStress_written_matrix,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,
    dotProduct_smul,hOrth,smul_zero,sub_zero]
  rw [← Matrix.mulVec_mulVec v (F z) ((g z)⁻¹*(F z)ᵀ),
    ← Matrix.mulVec_mulVec v (g z)⁻¹ (F z)ᵀ,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]

theorem horizon_null_tangent_emStress_zero_of_proportional
    (g F : Cov2) (z : SpaceTimeModel) (k v : Ix4 → ℝ)
    (hG : IsUnit (g z).det) (c : ℝ)
    (hProp : (F z)ᵀ *ᵥ k = c • ((g z)ᵀ *ᵥ k))
    (hOrth : k ⬝ᵥ (g z *ᵥ v) = 0) (hF : v ⬝ᵥ (F z *ᵥ k) = 0) :
    k ⬝ᵥ (Matrix.of (emStress g F z) *ᵥ v) = 0 := by
  rw [horizon_emStress_shadow_on_tangent g F z k v hOrth,hProp,smul_dotProduct,smul_eq_mul]
  rw [Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  rw [Matrix.mulVec_transpose,dotProduct_comm k (v ᵥ* F z),← Matrix.dotProduct_mulVec,hF,mul_zero]

end
end EMClassification
#print axioms EMClassification.horizon_null_tangent_emStress_zero_of_proportional
