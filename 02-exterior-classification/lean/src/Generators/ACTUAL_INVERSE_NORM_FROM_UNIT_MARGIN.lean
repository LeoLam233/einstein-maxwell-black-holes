import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4

open Set Filter Function
namespace EMClassification
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The same full written tube Jacobian controls the norm of
its local inverse differential. A unit lower bound on that
Jacobian is converted to an operator bound without assuming
global injectivity of the physical tube. -/
theorem horizon_actual_local_inverse_norm_from_unit_margin
    (L : E ≃L[ℝ] F) (m : ℝ) (hm : 0 < m)
    (hL : ∀ v : E, ‖v‖ = 1 → m ≤ ‖L v‖) :
    ‖L.symm.toContinuousLinearMap‖ ≤ m⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le)
  intro y
  let v := L.symm y
  by_cases hv : v = 0
  · change ‖v‖ ≤ m⁻¹ * ‖y‖
    rw [hv,norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _)
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    simp only [w,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  have h := hL w hw
  have hvL : L v = y := L.apply_symm_apply y
  change m ≤ ‖L (‖v‖⁻¹ • v)‖ at h
  rw [map_smul,hvL,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at h
  change ‖v‖ ≤ m⁻¹ * ‖y‖
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hm).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp h)

end
end EMClassification
#print axioms EMClassification.horizon_actual_local_inverse_norm_from_unit_margin
