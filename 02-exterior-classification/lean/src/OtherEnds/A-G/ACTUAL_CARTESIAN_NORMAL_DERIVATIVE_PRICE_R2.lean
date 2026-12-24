import TOD6_OTHER_END_ACTUAL_TG_NORMAL_DERIVATIVE
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On the same moving original cut, convert the covariant
Weingarten expression to the native Cartesian derivative while
retaining the Christoffel cost. K is the raised actual old Weingarten
row, not the derivative of a separately transported normal. -/
theorem other_end_actual_cartesian_normal_derivative_price_from_same_weingarten
    (h : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (v k G D : X) (W : ℝ)
    (Ck Cg Ch M : ℝ) (hk : ‖k‖ ≤ Ck*W)
    (hG : ‖G‖ ≤ Cg*W) (hM : ‖v‖ ≤ M)
    (hPair : |h k v| ≤ Ch*W) (hEq : D+G = -k+(h k v) • v) :
    ‖D‖ ≤ (Ck+Ch*M+Cg)*W := by
  have hPW : 0 ≤ Ch*W := (abs_nonneg _).trans hPair
  have h1 : ‖(h k v) • v‖ ≤ (Ch*M)*W := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ (Ch*W)*M := mul_le_mul hPair hM (norm_nonneg _) hPW
      _ = _ := by ring
  have hD : D = (-k+(h k v) • v)-G := by
    rw [←hEq,add_sub_cancel_right]
  rw [hD]
  calc
    _ ≤ ‖-k + (h k v) • v‖ + ‖G‖ := norm_sub_le _ _
    _ ≤ (‖-k‖ + ‖(h k v) • v‖) + ‖G‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (Ck + Ch*M + Cg)*W := by
      rw [norm_neg]
      nlinarith only [hk,h1,hG]

end
end EMClassification
#print axioms EMClassification.other_end_actual_cartesian_normal_derivative_price_from_same_weingarten

