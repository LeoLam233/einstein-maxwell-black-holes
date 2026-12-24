import TOD6_HORIZON_LOG_CHAIN_RULE_R4
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Function
namespace EMClassification
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

theorem horizon_log_shift_lipschitz
    (v : X → ℝ) {C : NNReal} (hv : LipschitzWith C v)
    (h0 : ∀ x, 0 ≤ v x) (m : ℝ) (τ : NNReal) (hτ : 0 < τ) :
    LipschitzWith (τ⁻¹*C) (fun x => Real.log (m+(τ:ℝ))-Real.log (v x+(τ:ℝ))) := by
  have ht : (0:ℝ) < τ := hτ
  have hLog : LipschitzOnWith τ⁻¹ Real.log (Ici (τ:ℝ)) := by
    apply (convex_Ici _).lipschitzOnWith_of_nnnorm_deriv_le
    · intro a ha
      exact (Real.hasDerivAt_log (ne_of_gt (ht.trans_le ha))).differentiableAt
    · intro a ha
      change ‖deriv Real.log a‖ ≤ ((τ⁻¹:NNReal):ℝ)
      rw [(Real.hasDerivAt_log (ne_of_gt (ht.trans_le ha))).deriv, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (ht.trans_le ha).le),NNReal.coe_inv]
      exact (inv_le_inv₀ (ht.trans_le ha) ht).2 ha
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx : v x+(τ:ℝ) ∈ Ici (τ:ℝ) := le_add_of_nonneg_left (h0 x)
  have hy : v y+(τ:ℝ) ∈ Ici (τ:ℝ) := le_add_of_nonneg_left (h0 y)
  have hD := hLog.dist_le_mul _ hx _ hy
  simp only [Real.dist_eq,add_sub_add_right_eq_sub] at hD
  rw [Real.dist_eq,show Real.log (m+(τ:ℝ))-Real.log (v x+(τ:ℝ)) -
      (Real.log (m+(τ:ℝ))-Real.log (v y+(τ:ℝ))) =
        -(Real.log (v x+(τ:ℝ))-Real.log (v y+(τ:ℝ))) by ring,abs_neg]
  exact hD.trans ((mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hv.dist_le_mul x y)
    (show 0 ≤ ((τ⁻¹:NNReal):ℝ) from (τ⁻¹).property)).trans_eq (by push_cast; ring))

theorem horizon_positive_part_weight_lipschitz
    (z : X → ℝ) {C : NNReal} (hz : LipschitzWith C z) :
    LipschitzWith C (fun x => 1+max 0 (z x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have hxy : |max 0 (z x)-max 0 (z y)| ≤ |z x-z y| := by
    by_cases hx : 0 ≤ z x <;> by_cases hy : 0 ≤ z y
    · rw [max_eq_right hx,max_eq_right hy]
    · rw [max_eq_right hx,max_eq_left (le_of_not_ge hy),sub_zero,abs_of_nonneg hx]
      exact (le_abs_self _).trans' (by linarith only [lt_of_not_ge hy])
    · rw [max_eq_left (le_of_not_ge hx),max_eq_right hy,zero_sub,abs_neg,abs_of_nonneg hy]
      exact (neg_le_abs _).trans' (by linarith only [lt_of_not_ge hx])
    · rw [max_eq_left (le_of_not_ge hx),max_eq_left (le_of_not_ge hy),sub_self,abs_zero]
      exact abs_nonneg _
  rw [show (1+max 0 (z x))-(1+max 0 (z y)) = max 0 (z x)-max 0 (z y) by ring]
  exact hxy.trans (by simpa only [Real.dist_eq] using hz.dist_le_mul x y)

end
end EMClassification
#print axioms EMClassification.horizon_log_shift_lipschitz
#print axioms EMClassification.horizon_positive_part_weight_lipschitz