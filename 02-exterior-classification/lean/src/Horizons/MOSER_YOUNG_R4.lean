import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- Absorb the bounded zeroth/first order terms of the logarithmic
inequality without differentiating the original divergence drift. -/
theorem horizon_moser_log_lower_bound {lam M D Z B J dv : ℝ}
    (hlam : 0 < lam) (hEll : lam*Z^2 ≤ B) (hCross : -(M*Z) ≤ J)
    (hZero : -D ≤ -(dv)) :
    (lam/2)*Z^2 - (M^2/(2*lam)+D) ≤ B+J-dv := by
  have hsq : 0 ≤ (lam*Z-M)^2 := sq_nonneg _
  have hY : M*Z ≤ (lam/2)*Z^2 + M^2/(2*lam) := by
    apply (le_of_mul_le_mul_left ?_ (show 0 < 2*lam by positivity))
    field_simp
    nlinarith only [hsq]
  linarith only [hEll,hCross,hZero,hY]

/-- The exact square-cutoff absorption used for the first
logarithmic Caccioppoli estimate. No Harnack estimate is assumed. -/
theorem horizon_moser_cutoff_absorb {lam M J η Z D : ℝ} (hlam : 0 < lam) :
    2*M*η*Z*D + 2*J*η*D ≤
      (lam/2)*η^2*Z^2 + ((2*M^2/lam)+|J|)*(D^2) + |J| *η^2 := by
  have h1 : 0 ≤ (lam*η*Z-2*M*D)^2 := sq_nonneg _
  have hY : 2*M*η*Z*D ≤ (lam/2)*η^2*Z^2 + (2*M^2/lam)*D^2 := by
    apply (le_of_mul_le_mul_left ?_ (show 0 < 2*lam by positivity))
    field_simp
    nlinarith only [h1]
  have h2 : 2*J*η*D ≤ |J| *(η^2 + D^2) := by
    calc
      _ ≤ |2*J*η*D| := le_abs_self _
      _ = |J| * (2*(|η| * |D|)) := by rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith only [sq_nonneg (|η| - |D|),sq_abs η,sq_abs D]
  linarith only [hY,h2]

end
end EMClassification
#print axioms EMClassification.horizon_moser_log_lower_bound
#print axioms EMClassification.horizon_moser_cutoff_absorb
