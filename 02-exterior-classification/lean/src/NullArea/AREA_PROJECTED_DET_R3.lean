import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

namespace EMClassification

/-- In the physical graph chart the inserted vertical is the first
standard coordinate vector. Expansion of the full inserted volume
therefore reads the Jacobian of the three horizontal coordinates. -/
theorem nullFlux_projected_det {R : Type*} [CommRing R] (W : Matrix (Fin 4) (Fin 4) R)
    (h₀ : W 0 0 = 1) (h₁ : ∀ i : Fin 3, W i.succ 0 = 0) :
    W.det = (W.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp [h₀,h₁]

end EMClassification

#print axioms EMClassification.nullFlux_projected_det
