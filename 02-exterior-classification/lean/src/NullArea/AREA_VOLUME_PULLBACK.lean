import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

namespace EMClassification

/-- The unsigned Lorentzian volume factor transforms by the absolute
Jacobian under an actual physical chart change. No orientation or
coordinate time sign is assumed. -/
theorem chartVolume_pullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G P : Matrix ι ι ℝ) :
    Real.sqrt |(P.transpose * G * P).det| = |P.det| * Real.sqrt |G.det| := by
  have h : (P.transpose * G * P).det = P.det^2 * G.det := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    ring
  rw [h,abs_mul,abs_of_nonneg (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem lorentzMetric_det_negative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J P : Matrix ι ι ℝ) (hJ : J.det < 0) (hP : P.det ≠ 0) :
    (P.transpose * J * P).det < 0 := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  convert mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hP) hJ using 1
  ring

end EMClassification

#print axioms EMClassification.chartVolume_pullback
#print axioms EMClassification.lorentzMetric_det_negative
