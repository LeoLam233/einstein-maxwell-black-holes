import TOD6_OTHER_END_ACTUAL_TWO_ROOT_CENTER_SLOPE_LOCAL_MAX_LIPSCHITZ
import TOD6_OTHER_END_ACTUAL_FIXED_PROJECTION_NATIVE_CARTESIAN_PRODUCT
open Set Filter Function Metric
namespace EMClassification
noncomputable section

/-- In a fixed true Cartesian projection product, the ordinary or
corner boundary lift has a uniform (center-independent) metric speed. -/
theorem other_end_actual_written_root_lift_cartesian_lipschitz
    (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (x : SpaceModel)
    (s : LabelPlane → ℝ) (U : Set LabelPlane) (C : NNReal)
    (hS : LipschitzOnWith C s U) :
    ∀ y ∈ U, ∀ z ∈ U,
      dist (x+E (y,s y)) (x+E (z,s z)) ≤
        (‖E.toContinuousLinearMap‖ * max 1 (C:ℝ)) * dist y z := by
  intro y hy z hz
  rw [dist_eq_norm,add_sub_add_left_eq_sub,←map_sub E]
  calc
    _ ≤ ‖E.toContinuousLinearMap‖ * ‖(y,s y)-(z,s z)‖ :=
      E.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖E.toContinuousLinearMap‖ * (max 1 (C:ℝ) * dist y z) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Prod.norm_def, max_le_iff]
      constructor
      · change ‖y-z‖ ≤ _
        rw [←dist_eq_norm]
        exact le_mul_of_one_le_left dist_nonneg (le_max_left _ _)
      · change ‖s y - s z‖ ≤ _
        rw [←dist_eq_norm]
        exact (hS.dist_le_mul y hy z hz).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    _ = _ := (mul_assoc _ _ _).symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_root_lift_cartesian_lipschitz
