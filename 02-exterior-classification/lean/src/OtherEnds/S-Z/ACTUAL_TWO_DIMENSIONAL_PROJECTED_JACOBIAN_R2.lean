import TOD6_OTHER_END_ACTUAL_HIT_PROJECTION_AREA_RECEIPT
import NULL_AREA_RESTRICTED_LABEL_JET_R3
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
open Set
namespace EMClassification
noncomputable section

/-- Euclidean projection to two genuine label axes uses the matrix
Jacobian, with absolute value also at rank-drop points. -/
theorem other_end_plane_projected_jacobian_is_sqrt_screen_gram
    (W : Matrix (Fin 2) (Fin 2) ℝ) :
    |W.det| = Real.sqrt
      ((W 0 0^2 + W 1 0^2) * (W 0 1^2 + W 1 1^2) -
        (W 0 0 * W 0 1 + W 1 0 * W 1 1)^2) := by
  rw [Matrix.det_fin_two]
  have h :
      ((W 0 0^2 + W 1 0^2) * (W 0 1^2 + W 1 1^2) -
        (W 0 0 * W 0 1 + W 1 0 * W 1 1)^2) =
          (W 0 0 * W 1 1 - W 0 1 * W 1 0)^2 := by ring
  rw [h,Real.sqrt_sq_eq_abs]

end
end EMClassification
#print axioms EMClassification.other_end_plane_projected_jacobian_is_sqrt_screen_gram