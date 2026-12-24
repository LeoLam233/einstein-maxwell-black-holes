import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalize the actual null logarithm by a positive linear
clock. The normalized log has literally zero derivative at every
point where the original curve's derivative exists and is radial. -/
theorem horizon_actual_normalized_log_zero_derivative
    (L : E →L[ℝ] ℝ) (u : ℝ → E) (s a : ℝ)
    (hu : HasDerivAt u (a • u s) s) (hL : L (u s) ≠ 0) :
    HasDerivAt (fun t => (L (u t))⁻¹ • u t) 0 s := by
  have h : HasDerivAt (fun t => L (u t)) (L (a • u s)) s := L.hasFDerivAt.comp_hasDerivAt s hu
  have hI := h.inv hL
  convert hI.smul hu using 1
  rw [map_smul,smul_eq_mul,smul_smul,← add_smul]
  have hK : (L (u s))⁻¹ * a + -(a * L (u s)) / L (u s) ^ 2 = 0 := by
    field_simp
    ring
  change 0 = (((L (u s))⁻¹ * a) + -(a * L (u s)) / L (u s) ^ 2) • u s
  rw [hK,zero_smul]

end
end EMClassification
#print axioms EMClassification.horizon_actual_normalized_log_zero_derivative
