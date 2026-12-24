import Mathlib.Analysis.InnerProductSpace.Basic

open scoped RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- The common improving unit direction for two nonopposite gap
gradients, used in C30R's true two-side argument. -/
theorem horizon_corner_nonopposite_gradient_limits_have_common_unit_direction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : u ≠ 0) (hv : v ≠ 0)
    (hOpp : ‖u‖⁻¹ • u ≠ -(‖v‖⁻¹ • v)) :
    ∃ e : E, ‖e‖ = 1 ∧ 0 < inner ℝ u e ∧ 0 < inner ℝ v e := by
  let U := ‖u‖⁻¹ • u
  let V := ‖v‖⁻¹ • v
  have hu₀ := norm_pos_iff.mpr hu
  have hv₀ := norm_pos_iff.mpr hv
  have hU : ‖U‖ = 1 := by
    simp only [U,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu₀)]
    exact inv_mul_cancel₀ hu₀.ne'
  have hV : ‖V‖ = 1 := by
    simp only [V,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv₀)]
    exact inv_mul_cancel₀ hv₀.ne'
  have huU : ‖u‖ • U = u := by dsimp [U]; rw [smul_smul,mul_inv_cancel₀ hu₀.ne',one_smul]
  have hvV : ‖v‖ • V = v := by dsimp [V]; rw [smul_smul,mul_inv_cancel₀ hv₀.ne',one_smul]
  let w := U+V
  have hw : w ≠ 0 := by
    intro h
    exact hOpp (eq_neg_of_add_eq_zero_left h)
  have hw₀ := norm_pos_iff.mpr hw
  have hUU : inner ℝ U U = 1 := by rw [real_inner_self_eq_norm_sq,hU,one_pow]
  have hVV : inner ℝ V V = 1 := by rw [real_inner_self_eq_norm_sq,hV,one_pow]
  have hMix : 0 < 1+inner ℝ U V := by
    have hp : 0 < inner ℝ w w := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hw₀
    dsimp [w] at hp
    rw [inner_add_left,inner_add_right,inner_add_right,hUU,hVV,real_inner_comm V U] at hp
    linarith only [hp,real_inner_comm U V]
  have hUw : 0 < inner ℝ U w := by change 0 < inner ℝ U (U+V); rw [inner_add_right,hUU]; exact hMix
  have hVw : 0 < inner ℝ V w := by
    change 0 < inner ℝ V (U+V)
    rw [inner_add_right,hVV]
    linarith only [hMix,real_inner_comm U V]
  let e := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := by
    simp only [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw₀)]
    exact inv_mul_cancel₀ hw₀.ne'
  refine ⟨e,he,?_,?_⟩
  · rw [←huU]
    simp only [e,real_inner_smul_left,real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hw₀) (mul_pos hu₀ hUw)
  · rw [←hvV]
    simp only [e,real_inner_smul_left,real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hw₀) (mul_pos hv₀ hVw)

end
end EMClassification
#print axioms EMClassification.horizon_corner_nonopposite_gradient_limits_have_common_unit_direction
