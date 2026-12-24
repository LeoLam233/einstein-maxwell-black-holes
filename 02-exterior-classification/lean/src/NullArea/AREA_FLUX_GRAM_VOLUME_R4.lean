import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt

namespace EMClassification

/-- The actual Gram determinant in the ray-flux box. The timelike
vertical may have arbitrary pairings with the screen vectors.
The only vanished entries use nullity and null orthogonality. -/
theorem nullFlux_gram_det (a b c d j h l : ℝ) :
    (!![a,b,c,d;
        b,0,0,0;
        c,0,j,h;
        d,0,h,l] : Matrix (Fin 4) (Fin 4) ℝ).det =
      -(b^2) * (j*l-h^2) := by
  rw [Matrix.det_succ_row _ (1 : Fin 4)]
  norm_num [Matrix.det_succ_row_zero,Matrix.det_fin_two,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove]
  ring

end EMClassification
#print axioms EMClassification.nullFlux_gram_det

namespace EMClassification

/-- Cancellation of the null vertical pairing in the chart change of
variables: metric volume applied to the vertical and three ray
derivatives is exactly the positive vertical factor times screen area. -/
theorem nullFlux_volume_eq
    (g W : Matrix (Fin 4) (Fin 4) ℝ) (a b c d j h l : ℝ)
    (hW : W.transpose * g * W =
      !![a,b,c,d; b,0,0,0; c,0,j,h; d,0,h,l])
    (hg : g.det ≤ 0) (hb : 0 ≤ b) (harea : 0 ≤ j*l-h^2) :
    Real.sqrt |g.det| * |W.det| = b * Real.sqrt (j*l-h^2) := by
  have hdet := congrArg Matrix.det hW
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,nullFlux_gram_det] at hdet
  have hsq : (Real.sqrt |g.det| * |W.det|)^2 =
      (b * Real.sqrt (j*l-h^2))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs,Real.sq_sqrt harea,
      abs_of_nonpos hg]
    calc
      -g.det * W.det ^ 2 = -(W.det * g.det * W.det) := by ring
      _ = b ^ 2 * (j*l-h^2) := by rw [hdet]; ring
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim id (fun hv => by
    have ha : 0 ≤ Real.sqrt |g.det| * |W.det| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have hd : 0 ≤ b * Real.sqrt (j*l-h^2) := mul_nonneg hb (Real.sqrt_nonneg _)
    linarith only [ha,hd,hv])

end EMClassification
#print axioms EMClassification.nullFlux_volume_eq
