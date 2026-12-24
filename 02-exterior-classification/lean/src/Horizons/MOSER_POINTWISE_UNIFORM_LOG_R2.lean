import TOD6_HORIZON_LOG_MOSER_REMOVE_TAU_R2
import TOD6_HORIZON_SOBOLEV_THREE_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_moser_pointwise_positive_from_uniform_log
    (v m L : ℝ) (hv : 0 ≤ v) (hm : 0 < m)
    (hLog : ∀ τ > (0:ℝ), 1+max 0 (Real.log (m+τ)-Real.log (v+τ)) ≤ L) :
    Real.exp (-L)*m ≤ v := by
  let τ := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hτp (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have hNt : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hτ : Tendsto τ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNt
  have hP (n : ℕ) : Real.exp (-L)*(m+τ n) ≤ v+τ n := by
    have hmτ := add_pos hm (hτp n)
    have hvτ := add_pos_of_nonneg_of_pos hv (hτp n)
    have h₁ := hLog (τ n) (hτp n)
    have h₂ : Real.log ((m+τ n)/(v+τ n)) ≤ L := by
      rw [Real.log_div hmτ.ne' hvτ.ne']
      linarith only [h₁,le_max_right (0:ℝ) (Real.log (m+τ n)-Real.log (v+τ n))]
    have he := Real.exp_le_exp.mpr h₂
    rw [Real.exp_log (div_pos hmτ hvτ)] at he
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hvτ).mp he) (Real.exp_nonneg (-L))
    rwa [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h
  have hA : Tendsto (fun n => Real.exp (-L)*(m+τ n)) atTop (𝓝 (Real.exp (-L)*m)) := by
    simpa only [add_zero] using (tendsto_const_nhds.mul (tendsto_const_nhds.add hτ))
  have hB : Tendsto (fun n => v+τ n) atTop (𝓝 v) := by
    simpa only [add_zero] using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)).add hτ)
  exact le_of_tendsto_of_tendsto hA hB (Eventually.of_forall hP)

end
end EMClassification
#print axioms EMClassification.horizon_moser_pointwise_positive_from_uniform_log