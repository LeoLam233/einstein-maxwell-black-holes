import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_TRUE_EXTENSION_RHS_R5

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The real vertical coordinate change preserves the exact Hessian
budget up to the square of its fixed operator norm. -/
theorem original_corner_fixed_axis_full_Hessian_bound
    (A : OriginalCornerVerticalDomain →L[ℝ] SpaceModel)
    (b : SpaceModel → ℝ) (x : OriginalCornerVerticalDomain)
    (hB : ContDiffAt ℝ (1+1) b (A x)) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ‖fderiv ℝ (fderiv ℝ b) (A x)‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ (b ∘ A)) x‖ ≤ C*‖A‖*‖A‖ := by
  let H := fderiv ℝ (fderiv ℝ b) (A x)
  rw [original_corner_fixed_axis_same_full_Hessian_read A b x hB]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖H (A y) (A v)‖ ≤ _
  calc
    ‖H (A y) (A v)‖ ≤ ‖H (A y)‖*‖A v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖H‖*‖A y‖)*‖A v‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm H _) (norm_nonneg _)
    _ ≤ (C*(‖A‖*‖y‖))*(‖A‖*‖v‖) := by
      have hAy := A.le_opNorm y
      have hAv := A.le_opNorm v
      calc
        _ ≤ (C*‖A y‖)*‖A v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBound (norm_nonneg _)) (norm_nonneg _)
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hAy hC) hAv (norm_nonneg _)
          (mul_nonneg hC (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = (C*‖A‖*‖A‖*‖y‖)*‖v‖ := by ring

end
end EMClassification
#print axioms EMClassification.original_corner_fixed_axis_full_Hessian_bound
