import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace EMClassification
noncomputable section

/-- The accelerated corner escapes so that its native AF price is
dominated by one ordinary translated integrable power. -/
theorem other_end_actual_corner_escape_radial_power_bound
    (R s α : ℝ) (hR : 0 < R) (hs : 0 ≤ s) (hα : 0 < α) :
    (R^2+s^2/2)^(-(1+α)/2) ≤ 2^(1+α)*(R+s)^(-(1+α)) := by
  have hX : 0 < R^2+s^2/2 := by nlinarith [sq_pos_of_pos hR,sq_nonneg s]
  have hQ : 0 < R+s := add_pos_of_pos_of_nonneg hR hs
  have hSQ : ((R+s)/2)^2 ≤ R^2+s^2/2 := by
    nlinarith [sq_nonneg (R-s),sq_nonneg R]
  have hSqrt : (R+s)/2 ≤ Real.sqrt (R^2+s^2/2) := by
    have hsqrt := Real.sq_sqrt hX.le
    by_contra! hn
    have hh := sq_lt_sq' (by linarith [Real.sqrt_nonneg (R^2+s^2/2)]) hn
    linarith
  calc
    (R^2+s^2/2)^(-(1+α)/2) =
        Real.sqrt (R^2+s^2/2)^(-(1+α)) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hX.le]
      congr 1
      ring
    _ ≤ ((R+s)/2)^(-(1+α)) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hQ) hSqrt (by linarith)
    _ = 2^(1+α)*(R+s)^(-(1+α)) := by
      rw [Real.div_rpow hQ.le (by norm_num),div_eq_mul_inv,←Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      rw [neg_neg,mul_comm]

end
end EMClassification
#print axioms EMClassification.other_end_actual_corner_escape_radial_power_bound