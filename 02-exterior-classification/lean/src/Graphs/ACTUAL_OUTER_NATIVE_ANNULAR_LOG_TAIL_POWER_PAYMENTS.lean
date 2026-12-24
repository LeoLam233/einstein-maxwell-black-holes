import TOD4_GRAPH_ACTUAL_OUTER_SUPERCRITICAL_SOURCE_LOG_ABSORPTION

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- C30R's true logarithmic weights are sublinear on the same
distinguished end.  This preserves the logarithmic error in
Ernst and shift rather than silently strengthening it away. -/
theorem actualOuter_original_log_weight_has_sublinear_tail
    (n : ℕ) :
    ∃ A≥0,(∀ r : ℝ,1≤r→(1+Real.log r)^n≤A*r^(1/6:ℝ)) ∧
      ∀ r : ℝ,max 1 (A^2)≤r→1≤(1+Real.log r)^n ∧ (1+Real.log r)^n≤r := by
  obtain ⟨A,A0,H⟩ := actualGraph_outer_log_power_absorbs_sixth_radial_gain n
  have W (r : ℝ) (r1 : 1≤r) : (1+Real.log r)^n≤A*r^(1/6:ℝ) := by
    have rp : 0<r := zero_lt_one.trans_le r1
    have R := mul_le_mul_of_nonneg_right (H r r1) (Real.rpow_nonneg rp.le (7/2:ℝ))
    calc
      _ = ((1+Real.log r)^n*r^(-(7/2):ℝ))*r^(7/2:ℝ) := by
        rw [mul_assoc,←Real.rpow_add rp,show (-(7/2):ℝ)+7/2=0 by norm_num,Real.rpow_zero,mul_one]
      _ ≤ (A*r^(-(10/3):ℝ))*r^(7/2:ℝ) := R
      _ = _ := by rw [mul_assoc,←Real.rpow_add rp,show (-(10/3):ℝ)+7/2=1/6 by norm_num]
  refine ⟨A,A0,W,?_⟩
  intro r rA
  have r1 : 1≤r := (le_max_left _ _).trans rA
  have S : A≤r^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq A0).symm.le.trans (Real.sqrt_le_sqrt ((le_max_right _ _).trans rA))
  have T : r^(1/6:ℝ)≤r^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
  have r0 : 0≤r := zero_le_one.trans r1
  constructor
  · have L : 1≤1+Real.log r := by linarith only [Real.log_nonneg r1]
    exact one_le_pow₀ L
  · calc
      _ ≤ A*r^(1/6:ℝ) := W r r1
      _ ≤ r^(1/2:ℝ)*r^(1/2:ℝ) := mul_le_mul S T (Real.rpow_nonneg r0 _) (Real.rpow_nonneg r0 _)
      _ = r := by rw [←Real.rpow_add (zero_lt_one.trans_le r1),
        show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_original_log_weight_has_sublinear_tail