import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace EMClassification

/-- The scalar step behind the original positivity-improved gradient
bound for the putative null stationary norm. The two Taylor upper
bounds are evaluated at the same allowed step in opposite directions. -/
theorem killingTail_positive_norm_gradient {f D C : ℝ}
    (hf : 0 < f) (hC : 0 < C)
    (hPlus : 0 ≤ f + Real.sqrt (2*f/C) * D + C * (Real.sqrt (2*f/C))^2 / 2)
    (hMinus : 0 ≤ f - Real.sqrt (2*f/C) * D + C * (Real.sqrt (2*f/C))^2 / 2) :
    |D| ≤ Real.sqrt (2*C*f) := by
  let h := Real.sqrt (2*f/C)
  have hp : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hs : h^2 = 2*f/C := Real.sq_sqrt (by positivity)
  have hcost : C*h^2/2 = f := by
    rw [hs]
    field_simp [hC.ne']
  have hD : h*|D| ≤ 2*f := by
    by_cases hsign : 0 ≤ D
    · rw [abs_of_nonneg hsign]
      nlinarith only [hMinus,hcost]
    · rw [abs_of_neg (lt_of_not_ge hsign)]
      nlinarith only [hPlus,hcost]
  have hproduct : h*Real.sqrt (2*C*f) = 2*f := by
    rw [show h = Real.sqrt (2*f/C) from rfl,← Real.sqrt_mul (by positivity)]
    rw [show (2*f/C)*(2*C*f) = (2*f)^2 by field_simp [hC.ne']]
    rw [Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : 0 < 2*f)]
  exact le_of_mul_le_mul_left (hproduct ▸ hD) hp

end EMClassification
#print axioms EMClassification.killingTail_positive_norm_gradient
