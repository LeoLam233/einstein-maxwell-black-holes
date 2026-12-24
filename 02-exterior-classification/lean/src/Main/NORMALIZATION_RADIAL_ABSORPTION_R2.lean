import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- The actual integrable weight in the initial-end Killing transport.
The constant is uniform in the outer endpoint used before the limit. -/
theorem killingTail_power_integral (α R U : ℝ) (hα : 0 < α) (hR : 0 < R) (hRU : R ≤ U) :
    (∫ r in R..U, r^(-1-α : ℝ)) ≤ R^(-α) / α := by
  have hU := hR.trans_le hRU
  have h₀ : ∀ r ∈ uIcc R U, 0 < r := by
    intro r hr
    rw [uIcc_of_le hRU] at hr
    exact hR.trans_le hr.1
  have hder (r : ℝ) (hr : r ∈ uIcc R U) :
      HasDerivAt (fun x : ℝ => x^(-α) / (-α)) (r^(-1-α : ℝ)) r := by
    have hq : HasDerivAt (fun x : ℝ => x^(-α)) (1 * (-α) * r^(-α-1)) r :=
      (hasDerivAt_id' r).rpow_const (Or.inl (h₀ r hr).ne')
    have h := hq.div_const (-α)
    convert h using 1
    rw [one_mul,show -α - 1 = -1 - α by ring]
    field_simp [hα.ne']
  have hcon : ContinuousOn (fun r : ℝ => r ^ (-1-α : ℝ)) (uIcc R U) := by
    intro r hr
    exact (continuousAt_id.rpow_const (Or.inl (h₀ r hr).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcon.intervalIntegrable]
  have hnon : 0 ≤ U^(-α) := Real.rpow_nonneg hU.le _
  field_simp [hα.ne']
  linarith only [hnon]

/-- Uniform absorption of the two integrated radial Killing transport
inequalities on a compact radial segment, with either endpoint b for
the skew derivative slot. -/
theorem killingTail_two_slot_absorption (M C ε T₀ Lb : ℝ)
    (hM : 0 ≤ M) (_hC : 0 ≤ C) (_hε : 0 ≤ ε) (hsmall : C*ε ≤ 1/2)
    (h : M ≤ C*(T₀+Lb)+C*ε*M) :
    M ≤ 2*C*(T₀+Lb) := by
  have hh := mul_le_mul_of_nonneg_right hsmall hM
  nlinarith only [h,hh]

end
end EMClassification
#print axioms EMClassification.killingTail_power_integral
#print axioms EMClassification.killingTail_two_slot_absorption
