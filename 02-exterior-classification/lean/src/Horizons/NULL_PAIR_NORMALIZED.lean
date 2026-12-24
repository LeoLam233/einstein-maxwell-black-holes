import TOD6_LORENTZ_INVERSE_BOOST_SCREEN_PARAM

namespace EMClassification
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Normalize the two constructed Lorentz-plane generators;
the sign relative to the same future unit time axis is strict. -/
theorem horizon_null_pair_from_plane
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (e m : E) (he : B e e = -1) (hm : B m m = 1)
    (h₁ : B e m = 0) (h₂ : B m e = 0) :
    let K := (Real.sqrt 2)⁻¹ • (e+m)
    let L := (Real.sqrt 2)⁻¹ • (e-m)
    B K K = 0 ∧ B L L = 0 ∧ B K L = -1 ∧
      B e K < 0 ∧ B e L < 0 := by
  let c := (Real.sqrt 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hs : c*c = (1:ℝ)/2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    dsimp [c]
    rw [← mul_inv,← pow_two,h]
    norm_num
  change B (c • (e+m)) (c • (e+m)) = 0 ∧ B (c • (e-m)) (c • (e-m)) = 0 ∧
    B (c • (e+m)) (c • (e-m)) = -1 ∧ B e (c • (e+m)) < 0 ∧ B e (c • (e-m)) < 0
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,he,hm,h₁,h₂]
  constructor
  · ring
  constructor
  · ring
  constructor
  · nlinarith only [hs]
  constructor <;> linarith only [hc]

end
end EMClassification
#print axioms EMClassification.horizon_null_pair_from_plane

