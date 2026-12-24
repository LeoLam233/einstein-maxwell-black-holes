import TOD4_S1_ACTUAL_TEMPORAL_SAME_PATH_SMOOTH_AVERAGE_MARGIN_R3

open Set Filter Function MeasureTheory EMClassification.WedgeEdge
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Read the derivative of the smooth original average from its
one-sided comparison with the fixed-measure paths. This avoids
demanding the parallel transport or cone condition outside the
actual signed observation interval. -/
theorem actualS1_temporal_original_smooth_derivative_ge_right_path_growth
    (F A : ℝ→ℝ) (d c : ℝ) (D : HasDerivAt F d 0)
    (Z : F 0=A 0) (same : F=ᶠ[𝓝[>] (0:ℝ)] A)
    (inc : ∀ᶠ t in 𝓝[>] (0:ℝ),A 0+c*t≤A t) :
    c≤d := by
  have L : Tendsto (slope F 0) (𝓝[>] (0:ℝ)) (𝓝 d) :=
    D.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ T=>ne_of_gt T)
  have Lim : ∀ᶠ t in 𝓝[>] (0:ℝ),c≤slope F 0 t := by
    filter_upwards [inc,same,(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with t T E P
    rw [slope_def_field,sub_zero,Z,E]
    exact (le_div_iff₀ P).mpr (by linarith only [T])
  exact ge_of_tendsto L Lim

theorem actualS1_temporal_same_original_smooth_average_has_margin_from_right_paths
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (P : TemporalPathLengthSystem X) (A : Set X) (C : ℝ) (C0 : 0≤C)
    (vm : Measurable (temporalValue P A C)) (φ : ℝ→Z→X) (M : ∀ t,Measurable (φ t))
    (c d : ℝ) (F : ℝ→ℝ) (D : HasDerivAt F d 0)
    (Z0 : F 0=∫ z,temporalValue P A C (φ 0 z) ∂μ)
    (same : ∀ᶠ t in 𝓝[>] (0:ℝ),F t=∫ z,temporalValue P A C (φ t z) ∂μ)
    (path : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᵐ z ∂μ,
      ∃ u,P.path (φ 0 z) (φ t z) u ∧ c*t≤u) :
    c≤d := by
  let V := fun t z=>temporalValue P A C (φ t z)
  have I (t : ℝ) : Integrable (V t) μ := by
    apply (integrable_const (P.lengthBound+C)).mono'
      ((vm.comp (M t)).aestronglyMeasurable)
    filter_upwards with z
    obtain ⟨A0,H⟩ := actualS1_temporal_same_path_value_nonnegative_bounded P A C C0 (φ t z)
    change ‖V t z‖≤P.lengthBound+C
    rw [Real.norm_eq_abs,abs_of_nonneg A0]
    exact H
  refine actualS1_temporal_original_smooth_derivative_ge_right_path_growth
    F (fun t=>∫ z,V t z ∂μ) d c D Z0 same ?_
  filter_upwards [path] with t T
  apply temporal_actual_averaged_increment μ V t c (I 0) (I t)
  filter_upwards [T] with z Z'
  obtain ⟨u,U,Q⟩ := Z'
  have H : V 0 z+c*t≤V 0 z+u := by linarith only [Q]
  exact H.trans (temporal_value_increases_by_actual_length P A C C0 U)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_temporal_original_smooth_derivative_ge_right_path_growth
#print axioms EMClassification.Tod4.actualS1_temporal_same_original_smooth_average_has_margin_from_right_paths