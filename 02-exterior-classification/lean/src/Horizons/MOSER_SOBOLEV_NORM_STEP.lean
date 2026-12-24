import TOD6_HORIZON_MOSER_ACTUAL_FACTORS_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EMClassification
noncomputable section

/-- The three-dimensional Sobolev exponent turns the actual weighted
energy budget into the manuscript's p to 3p moment step, with exactly
one p-th root of its prefactor. -/
theorem horizon_moser_sobolev_norm_step
    {X Y Z Cs E p : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hE : 0 ≤ E) (hp : 0 < p)
    (hS : X ^ (1/6:ℝ) ≤ Cs * Y ^ (1/2:ℝ))
    (hEn : Y ≤ E*Z) :
    X ^ (3*p)⁻¹ ≤ (Cs^2*E) ^ p⁻¹ * Z ^ p⁻¹ := by
  have hSq := pow_le_pow_left₀ (Real.rpow_nonneg hX _) hS 2
  have hX₃ : (X ^ (1/6:ℝ))^2 = X ^ (1/3:ℝ) := by
    rw [← Real.rpow_two,← Real.rpow_mul hX]
    norm_num
  have hY₁ : (Y ^ (1/2:ℝ))^2 = Y := by
    rw [← Real.rpow_two,← Real.rpow_mul hY]
    norm_num
  rw [hX₃,mul_pow,hY₁] at hSq
  have hW : X ^ (1/3:ℝ) ≤ (Cs^2*E)*Z := by
    exact hSq.trans ((mul_le_mul_of_nonneg_left hEn (sq_nonneg _)).trans_eq (by ring))
  have hR := Real.rpow_le_rpow (Real.rpow_nonneg hX _) hW (inv_nonneg.mpr hp.le)
  rw [← Real.rpow_mul hX,Real.mul_rpow (mul_nonneg (sq_nonneg _) hE) hZ] at hR
  have hArg : (1/3:ℝ) * p⁻¹ = (3*p)⁻¹ := by field_simp
  rwa [hArg] at hR

end
end EMClassification
#print axioms EMClassification.horizon_moser_sobolev_norm_step