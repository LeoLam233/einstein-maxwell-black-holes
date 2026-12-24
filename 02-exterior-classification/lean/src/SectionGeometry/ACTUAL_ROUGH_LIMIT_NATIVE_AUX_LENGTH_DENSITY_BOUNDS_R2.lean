import TOD4_S1_ACTUAL_TEMPORAL_LOCAL_CLOCK_CAUSAL_LIMIT_R3
import TOD4_S1_ACTUAL_COMPACT_WIDENED_AUXILIARY_UNIT_CHART_SPEED_R2

open Set Filter Function Metric MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Strict actual clock chords control the derivative norm from below
at every genuine differentiability point of the same limiting curve. -/
theorem actualS1_same_limit_derivative_has_exact_clock_lower_speed
    (b : ℝ→SpaceTimeModel) (ell : SpaceTimeModel→L[ℝ]ℝ) (a d t m : ℝ)
    (T : t∈Ioo a d) (_m0 : 0<m) (D : DifferentiableAt ℝ b t)
    (clock : ∀ s∈Ioo a d,∀ q∈Ioo a d,s≤q→m*(q-s)≤ell (b q-b s)) :
    m/(‖ell‖+1)≤‖deriv b t‖ := by
  have near : ∀ᶠ s in 𝓝[>] t,s∈Ioo a d :=
    (show ∀ᶠ s in 𝓝 t,s∈Ioo a d from Ioo_mem_nhds T.1 T.2).filter_mono nhdsWithin_le_nhds
  have E : ∀ᶠ s in 𝓝[>] t,m*(s-t)≤ell (b s-b t) := by
    filter_upwards [near,(self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] t,t<s)] with s S ts
    exact clock t T s S ts.le
  have H := actualS1_actual_limit_clock_positive_derivative b ell t m D E
  have A : m≤(‖ell‖+1)*‖deriv b t‖ := by
    calc
      _≤ell (deriv b t) := H
      _≤‖ell (deriv b t)‖ := le_abs_self _
      _≤‖ell‖*‖deriv b t‖ := ell.le_opNorm _
      _≤_ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  exact (div_le_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)).mpr
    (by simpa only [mul_comm] using A)

theorem actualS1_same_limit_derivative_has_native_local_lipschitz_upper_speed
    (b : ℝ→SpaceTimeModel) (a d t : ℝ) (T : t∈Ioo a d) (K : NNReal)
    (L : LipschitzOnWith K b (Ioo a d)) (D : DifferentiableAt ℝ b t) :
    ‖deriv b t‖≤K := by
  have N : ∀ᶠ s in 𝓝[>] t,s∈Ioo a d :=
    (show ∀ᶠ s in 𝓝 t,s∈Ioo a d from Ioo_mem_nhds T.1 T.2).filter_mono nhdsWithin_le_nhds
  have V : Tendsto (fun s=>‖slope b t s‖) (𝓝[>] t) (𝓝 ‖deriv b t‖) :=
    (D.hasDerivAt.tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ h=>ne_of_gt h))).norm
  apply le_of_tendsto V
  filter_upwards [N,(self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] t,t<s)] with s S hs
  rw [slope_def_module,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr hs)),
    ←dist_eq_norm]
  have H := L.dist_le_mul s S t T
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hs)] at H
  rw [←div_eq_inv_mul]
  exact (div_le_iff₀ (sub_pos.mpr hs)).mpr H

/-- On a genuine original compact chart window the rough same-curve
arclength density is strictly bounded above and below a.e. It is not
claimed to be one prior to changing the native parameter. -/
theorem actualS1_same_rough_arclength_density_has_true_two_sided_bounds
    (A : SpaceTimeModel→ChartBilinear) (b : ℝ→SpaceTimeModel)
    (ell : SpaceTimeModel→L[ℝ]ℝ) (a d m α β : ℝ) (m0 : 0<m) (α0 : 0<α) (β0 : 0<β)
    (K : NNReal) (L : LipschitzOnWith K b (Ioo a d))
    (D : ∀ᵐ t ∂(volume : Measure ℝ),t∈Ioo a d→DifferentiableAt ℝ b t)
    (clock : ∀ s∈Ioo a d,∀ q∈Ioo a d,s≤q→m*(q-s)≤ell (b q-b s))
    (comp : ∀ t∈Ioo a d,∀ u : SpaceTimeModel,
      α*‖u‖^2≤A (b t) u u ∧ A (b t) u u≤β*‖u‖^2) :
    let ρ := fun t=>Real.sqrt (A (b t) (deriv b t) (deriv b t))
    ∃ c>0,∃ C≥0,∀ᵐ t ∂(volume : Measure ℝ),t∈Ioo a d→c≤ρ t ∧ ρ t≤C := by
  intro ρ
  let q := m/(‖ell‖+1)
  have q0 : 0<q := div_pos m0 (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
  let c := Real.sqrt α*q
  let C := Real.sqrt β*(K:ℝ)
  refine ⟨c,mul_pos (Real.sqrt_pos.mpr α0) q0,C,
    mul_nonneg (Real.sqrt_nonneg _) K.coe_nonneg,?_⟩
  filter_upwards [D] with t Dt T
  have A₁ := actualS1_same_limit_derivative_has_exact_clock_lower_speed b ell a d t m T m0 (Dt T) clock
  have A₂ := actualS1_same_limit_derivative_has_native_local_lipschitz_upper_speed b a d t T K L (Dt T)
  have Q := comp t T (deriv b t)
  have S₁ := Real.sqrt_le_sqrt Q.1
  have S₂ := Real.sqrt_le_sqrt Q.2
  rw [Real.sqrt_mul α0.le,Real.sqrt_sq (norm_nonneg _)] at S₁
  rw [Real.sqrt_mul β0.le,Real.sqrt_sq (norm_nonneg _)] at S₂
  exact ⟨(mul_le_mul_of_nonneg_left A₁ (Real.sqrt_nonneg _)).trans S₁,
    S₂.trans (mul_le_mul_of_nonneg_left A₂ (Real.sqrt_nonneg _))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_limit_derivative_has_exact_clock_lower_speed
#print axioms EMClassification.Tod4.actualS1_same_limit_derivative_has_native_local_lipschitz_upper_speed
#print axioms EMClassification.Tod4.actualS1_same_rough_arclength_density_has_true_two_sided_bounds
