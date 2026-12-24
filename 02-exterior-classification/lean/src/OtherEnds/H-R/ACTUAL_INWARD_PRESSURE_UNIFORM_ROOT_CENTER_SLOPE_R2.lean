import TOD6_OTHER_END_ACTUAL_ACTIVE_CONSTRAINT_SAME_PROJECTION_ROOT
import TOD6_OTHER_END_ACTUAL_FIXED_LIMIT_AXIS_CAP_PRESSURE_R2
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The same one-sided original null constraint pays a uniformly
transverse written branch in the fixed oblique chart. The estimated
slope does not depend on the defining function's scale κ. -/
theorem other_end_actual_inward_pressure_uniform_root_center_slope
    (P : SpaceModel →L[ℝ] LabelPlane) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel)
    (e x v : SpaceModel) (hE : ∀ z, P (E z) = z.1) (he : E (0,1) = e)
    (f : SpaceModel → ℝ) (hf : f x = 0) (hcf : ContDiffAt ℝ ∞ f x)
    (G : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ) (κ a C : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) (hC : 0 ≤ C) (hPos : a ≤ G v e)
    (hBound : ∀ w, |G v w| ≤ C*‖w‖)
    (hRead : ∀ w, fderiv ℝ f x w = κ*G v w) :
    ∃ b : LabelPlane → ℝ, b 0 = 0 ∧ ContDiffAt ℝ ∞ b 0 ∧
      (∀ᶠ y in 𝓝 (0:LabelPlane), f (x+E (y,b y)) = 0) ∧
      (∀ y, P (x+E (y,b y)) = P x+y) ∧
      ‖fderiv ℝ b 0‖ ≤ C*‖E.toContinuousLinearMap‖/a := by
  have hP : 0 < fderiv ℝ f x e := by rw [hRead]; exact mul_pos hκ (ha.trans_le hPos)
  obtain ⟨b,h0,hc,hZ,hProj,hD⟩ :=
    other_end_actual_active_constraint_solves_in_same_fixed_projection P E e x hE he f hf hcf hP
  refine ⟨b,h0,hc,hZ,hProj,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [Real.norm_eq_abs,hD,hRead,hRead,abs_div,abs_neg,abs_mul,abs_of_pos hκ,abs_mul,abs_of_pos hκ,
    abs_of_pos (ha.trans_le hPos)]
  rw [show κ*|G v (E (w,0))|/(κ*G v e) = |G v (E (w,0))|/G v e by
    field_simp [hκ.ne', (ha.trans_le hPos).ne']]
  have hEw : ‖E (w,0)‖ ≤ ‖E.toContinuousLinearMap‖*‖w‖ := by
    simpa [Prod.norm_def] using E.toContinuousLinearMap.le_opNorm (w,0)
  calc
    _ ≤ |G v (E (w,0))|/a := div_le_div_of_nonneg_left (abs_nonneg _) ha hPos
    _ ≤ (C*‖E (w,0)‖)/a := div_le_div_of_nonneg_right (hBound _) ha.le
    _ ≤ (C*(‖E.toContinuousLinearMap‖*‖w‖))/a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEw hC) ha.le
    _ = _ := by ring

end
end EMClassification
#print axioms EMClassification.other_end_actual_inward_pressure_uniform_root_center_slope