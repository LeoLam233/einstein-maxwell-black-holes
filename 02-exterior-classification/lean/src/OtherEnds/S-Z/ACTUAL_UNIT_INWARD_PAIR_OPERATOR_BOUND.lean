import TOD6_OTHER_END_ACTUAL_SWEPT_CUT_PROJECTION_FROM_SPD
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set Function
namespace EMClassification
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform physical pressure against an actual h-unit conormal,
using the genuine cut quadratic form and its uniform upper price. -/
theorem other_end_actual_unit_inward_pair_operator_bound
    (h : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hSym : ∀ v w, h v w = h w v)
    (hNonneg : ∀ w, 0 ≤ h w w)
    (hUpper : ∀ w, h w w ≤ C*‖w‖^2)
    (n w : X) (hN : h n n = 1) :
    |h w n| ≤ Real.sqrt C * ‖w‖ := by
  let t := h w n
  have hTest := hNonneg (w-t • n)
  have hEq : h (w-t • n) (w-t • n) = h w w - t^2 := by
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hN,hSym n w,mul_one]
    dsimp [t]
    ring
  rw [hEq] at hTest
  have ht : t^2 ≤ C*‖w‖^2 := (sub_nonneg.mp hTest).trans (hUpper w)
  have hBound : 0 ≤ Real.sqrt C * ‖w‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hSq : (Real.sqrt C * ‖w‖)^2 = C*‖w‖^2 := by rw [mul_pow,Real.sq_sqrt hC]
  change |t| ≤ Real.sqrt C * ‖w‖
  nlinarith only [ht,hBound,hSq,sq_abs t,abs_nonneg t]

end
end EMClassification
#print axioms EMClassification.other_end_actual_unit_inward_pair_operator_bound