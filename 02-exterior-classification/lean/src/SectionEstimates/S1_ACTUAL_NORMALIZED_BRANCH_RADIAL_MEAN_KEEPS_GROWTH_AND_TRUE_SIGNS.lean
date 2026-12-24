import TOD4_S1_ACTUAL_TEMPORAL_AVERAGE_RIGHT_PATH_GROWTH_R2

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A single bounded Borel read of the rough function in an actual
source branch suffices. It need not descend to one globally measurable
spacetime value. The fixed transported mass divides out exactly so
the derivative bound is in the original unit auxiliary speed. -/
theorem actualS1_same_normalized_branch_mean_retains_original_right_growth
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (ρ : Z→ℝ) (ρI : Integrable ρ μ) (ρ0 : ∀ z,0≤ρ z)
    (mass : 0<∫ z,ρ z ∂μ)
    (g : ℝ→Z→ℝ) (D : ℝ) (gB : ∀ t z,0≤g t z ∧ g t z≤D)
    (gM : ∀ t,AEStronglyMeasurable (g t) μ)
    (F : ℝ→ℝ) (d c : ℝ) (FD : HasDerivAt F d 0)
    (Z0 : F 0=(∫ z,ρ z*g 0 z ∂μ)/(∫ z,ρ z ∂μ))
    (same : ∀ᶠ t in 𝓝[>] (0:ℝ),F t=(∫ z,ρ z*g t z ∂μ)/(∫ z,ρ z ∂μ))
    (inc : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᵐ z ∂μ,0<ρ z→g 0 z+c*t≤g t z) :
    c≤d := by
  let m := ∫ z,ρ z ∂μ
  let A := fun t => ∫ z,ρ z*g t z ∂μ
  have I (t : ℝ) : Integrable (fun z=>ρ z*g t z) μ := by
    refine (ρI.mul_const D).mono' (ρI.aestronglyMeasurable.mul (gM t)) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ρ0 z) (gB t z).1)]
    exact mul_le_mul_of_nonneg_left (gB t z).2 (ρ0 z)
  refine actualS1_temporal_original_smooth_derivative_ge_right_path_growth F (fun t=>A t/m) d c FD Z0 same ?_
  filter_upwards [inc] with t T
  have point : ∀ᵐ z ∂μ,ρ z*g 0 z+(c*t)*ρ z≤ρ z*g t z := by
    filter_upwards [T] with z Z
    by_cases H : 0<ρ z
    · rw [show ρ z*g 0 z+(c*t)*ρ z=ρ z*(g 0 z+c*t) by ring]
      exact mul_le_mul_of_nonneg_left (Z H) H.le
    · rw [le_antisymm (le_of_not_gt H) (ρ0 z),zero_mul,mul_zero,add_zero,zero_mul]
  have E := integral_mono_ae ((I 0).add (ρI.const_mul (c*t))) (I t) point
  change (∫ z,ρ z*g 0 z+(c*t)*ρ z ∂μ)≤A t at E
  rw [integral_add (I 0) (ρI.const_mul (c*t)),integral_const_mul] at E
  apply (le_div_iff₀ mass).mpr
  change (A 0/m+c*t)*m≤A t
  rw [add_mul,div_mul_cancel₀ _ mass.ne']
  exact E

/-- The branchwise positive normalized average reads any signed
gap on the entire active physical support at the same center.
The mass and the test need not be the same for the two sign bands. -/
theorem actualS1_same_normalized_branch_mean_preserves_every_active_value_lower_upper_bound
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (ρ g : Z→ℝ)
    (Iρ : Integrable ρ μ) (ρ0 : ∀ z,0≤ρ z) (mass : 0<∫ z,ρ z ∂μ)
    (I : Integrable (fun z=>ρ z*g z) μ) (L U : ℝ)
    (signs : ∀ᵐ z ∂μ,0<ρ z→L≤g z ∧ g z≤U) :
    L≤(∫ z,ρ z*g z ∂μ)/(∫ z,ρ z ∂μ) ∧ (∫ z,ρ z*g z ∂μ)/(∫ z,ρ z ∂μ)≤U := by
  have low : ∀ᵐ z ∂μ,L*ρ z≤ρ z*g z := by
    filter_upwards [signs] with z Z
    by_cases A : 0<ρ z
    · rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left (Z A).1 A.le
    · rw [le_antisymm (le_of_not_gt A) (ρ0 z),mul_zero,zero_mul]
  have high : ∀ᵐ z ∂μ,ρ z*g z≤U*ρ z := by
    filter_upwards [signs] with z Z
    by_cases A : 0<ρ z
    · rw [mul_comm U]
      exact mul_le_mul_of_nonneg_left (Z A).2 A.le
    · rw [le_antisymm (le_of_not_gt A) (ρ0 z),mul_zero,zero_mul]
  have A := integral_mono_ae (Iρ.const_mul L) I low
  have B := integral_mono_ae I (Iρ.const_mul U) high
  rw [integral_const_mul] at A B
  exact ⟨(le_div_iff₀ mass).mpr A,(div_le_iff₀ mass).mpr B⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_normalized_branch_mean_retains_original_right_growth
#print axioms EMClassification.Tod4.actualS1_same_normalized_branch_mean_preserves_every_active_value_lower_upper_bound
