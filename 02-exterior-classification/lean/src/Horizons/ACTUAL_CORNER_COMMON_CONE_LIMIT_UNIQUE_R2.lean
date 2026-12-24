import TOD6_HORIZON_ACTUAL_CORNER_GAP_COMMON_GRADIENT_ANGLE_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- If two limiting physical gradient pairs see the same interior
cone ray, equal-reference gradient comparisons force the pairs to
coincide as that ray approaches the original corner. -/
theorem horizon_corner_common_interior_radial_comparison_forces_one_limit
    {E : Type*} [PseudoMetricSpace E]
    (p q : ℕ → E) (P Q : E)
    (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q))
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hCompare : ∀ s ∈ Ioo 0 δ, ∃ x : E,
      (∀ᶠ j in atTop, dist (p j) x ≤ C*s) ∧ (∀ᶠ j in atTop, dist (q j) x ≤ C*s)) :
    dist P Q = 0 := by
  have hPrice (s : ℝ) (hs : s ∈ Ioo 0 δ) : dist P Q ≤ (2*C)*s := by
    obtain ⟨x,hpx,hqx⟩ := hCompare s hs
    have hP : dist P x ≤ C*s :=
      le_of_tendsto (continuous_dist.continuousAt.tendsto.comp (hp.prodMk_nhds tendsto_const_nhds)) hpx
    have hQ : dist Q x ≤ C*s :=
      le_of_tendsto (continuous_dist.continuousAt.tendsto.comp (hq.prodMk_nhds tendsto_const_nhds)) hqx
    have h := dist_triangle P x Q
    rw [dist_comm x Q] at h
    linarith only [h,hP,hQ]
  by_contra h
  have hD : 0 < dist P Q := lt_of_le_of_ne dist_nonneg (Ne.symm h)
  let ε := min (δ/2) (dist P Q/(4*(C+1)))
  have hε : 0 < ε := lt_min (half_pos hδ) (div_pos hD (by positivity))
  have hεδ : ε < δ := (min_le_left ..).trans_lt (half_lt_self hδ)
  have hSmall : ε ≤ dist P Q/(4*(C+1)) := min_le_right ..
  have hAbs : ε*(4*(C+1)) ≤ dist P Q := (le_div_iff₀ (by positivity)).mp hSmall
  have h := hPrice ε ⟨hε,hεδ⟩
  have hMul := mul_nonneg hC hε.le
  nlinarith only [h,hAbs,hε,hMul]

theorem horizon_corner_common_interior_radial_comparison_unique_pair
    {E : Type*} [MetricSpace E]
    (p q : ℕ → E) (P Q : E)
    (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q))
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hCompare : ∀ s ∈ Ioo 0 δ, ∃ x : E,
      (∀ᶠ j in atTop, dist (p j) x ≤ C*s) ∧ (∀ᶠ j in atTop, dist (q j) x ≤ C*s)) :
    P = Q :=
  dist_eq_zero.mp (horizon_corner_common_interior_radial_comparison_forces_one_limit
    p q P Q hp hq C δ hC hδ hCompare)

end
end EMClassification
#print axioms EMClassification.horizon_corner_common_interior_radial_comparison_forces_one_limit
#print axioms EMClassification.horizon_corner_common_interior_radial_comparison_unique_pair
