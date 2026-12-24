import TOD6_OTHER_END_ACTUAL_TWO_SIGNED_ROOTS_NATIVE_PROJECTION_ROOM_R3
import TOD6_OTHER_END_ACTUAL_INWARD_PRESSURE_UNIFORM_ROOT_CENTER_SLOPE_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Pay the derivative price for the particular root already selected
in the common physical room, rather than constructing a different germ. -/
theorem other_end_actual_existing_signed_root_obeys_same_pressure_norm
    (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel)
    (e x v : SpaceModel) (f : SpaceModel → ℝ) (b : LabelPlane → ℝ)
    (G : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ) (κ a C : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) (hC : 0 ≤ C)
    (hPos : a ≤ G v e) (hBound : ∀ w, |G v w| ≤ C * ‖w‖)
    (hRead : ∀ w, fderiv ℝ f x w = κ * G v w)
    (hb : ∀ w : LabelPlane, fderiv ℝ b 0 w =
      -fderiv ℝ f x (E (w,0)) / fderiv ℝ f x e) :
    ‖fderiv ℝ b 0‖ ≤ C * ‖E.toContinuousLinearMap‖ / a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [Real.norm_eq_abs,hb,hRead,hRead,abs_div,abs_neg,abs_mul,abs_of_pos hκ,abs_mul,abs_of_pos hκ,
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
#print axioms EMClassification.other_end_actual_existing_signed_root_obeys_same_pressure_norm