import TOD6_HORIZON_GENERATOR_ACTUAL_INFINITE_BRANCH_SLICE_LAUNCH

open Set
namespace EMClassification

/-- The screen direction for the infinite-branch ODE comes from its
    actual launch point; it is not a new direction chosen by the flow. -/
theorem horizon_actual_slice_launch_screen_unit
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (b : B) (hb : 0 < ‖b‖) :
    ∃ e : B, ‖e‖ = 1 ∧ b = ‖b‖ • e := by
  let e := ‖b‖⁻¹ • b
  refine ⟨e,?_,?_⟩
  · dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb), inv_mul_cancel₀ hb.ne']
  · dsimp only [e]
    rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]

end EMClassification
#print axioms EMClassification.horizon_actual_slice_launch_screen_unit