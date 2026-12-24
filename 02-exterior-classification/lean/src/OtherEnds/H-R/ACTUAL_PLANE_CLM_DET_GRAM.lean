import TOD6_OTHER_END_ACTUAL_TWO_DIMENSIONAL_PROJECTED_JACOBIAN_R2
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
open Set
namespace EMClassification
noncomputable section

theorem other_end_true_plane_CLM_det_is_screen_gram
    (D : LabelPlane →L[ℝ] LabelPlane) :
    |D.det| = Real.sqrt
      (((D ((EuclideanSpace.basisFun (Fin 2) ℝ) 0)) 0 ^ 2 +
          (D ((EuclideanSpace.basisFun (Fin 2) ℝ) 0)) 1 ^ 2) *
       ((D ((EuclideanSpace.basisFun (Fin 2) ℝ) 1)) 0 ^ 2 +
          (D ((EuclideanSpace.basisFun (Fin 2) ℝ) 1)) 1 ^ 2) -
       ((D ((EuclideanSpace.basisFun (Fin 2) ℝ) 0)) 0 *
          (D ((EuclideanSpace.basisFun (Fin 2) ℝ) 1)) 0 +
        (D ((EuclideanSpace.basisFun (Fin 2) ℝ) 0)) 1 *
          (D ((EuclideanSpace.basisFun (Fin 2) ℝ) 1)) 1)^2) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let W : Matrix (Fin 2) (Fin 2) ℝ := fun i j => D (b j) i
  have hW : LinearMap.toMatrix b b D.toLinearMap = W := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  change |LinearMap.det D.toLinearMap| = _
  rw [←LinearMap.det_toMatrix b,hW]
  exact other_end_plane_projected_jacobian_is_sqrt_screen_gram W

end
end EMClassification
#print axioms EMClassification.other_end_true_plane_CLM_det_is_screen_gram

