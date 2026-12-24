import RAY_ACTUAL_NORMALIZED_AREA_R2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace EMClassification

/-- A change of the two basis vectors in the actual two-dimensional
label tangent space changes each written Gram determinant by the same
squared factor. This factor cancels in the physical area density. -/
theorem rayGram_change_basis_det (G P : Matrix (Fin 2) (Fin 2) ℝ) :
    (P.transpose * G * P).det = P.det^2 * G.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem normalizedRayArea_basis_factor (D : ℝ → ℝ) (r : ℝ) (hr : r ≠ 0) :
    normalizedRayArea (fun t => r^2 * D t) = normalizedRayArea D := by
  funext s
  unfold normalizedRayArea
  dsimp only
  rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hr)

end EMClassification

#print axioms EMClassification.rayGram_change_basis_det
#print axioms EMClassification.normalizedRayArea_basis_factor
