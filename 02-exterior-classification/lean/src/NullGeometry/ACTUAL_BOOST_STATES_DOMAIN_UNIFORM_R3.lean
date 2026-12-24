import TOD6_HORIZON_UNIFORM_BOOST_VELOCITY_R3
import TOD6_ACTUAL_BOOST_STATES_LIMIT

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- All fixed small boost parameters are eventually in both sides
of the same actual physical IVP. The inverse longitudinal factor
is eventually at most one, so one parameter box works on both
sides even while the forward stationary derivative escapes. -/
theorem horizon_actual_boost_open_box_eventually_in_domain
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) {w : ℕ → SpaceTimeModel}
    (hw : Tendsto w atTop (𝓝 z)) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop)
    (K U V K' U' V' : ℕ → SpaceTimeModel)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ᶠ n in atTop, ‖K n‖ ≤ C ∧ ‖U n‖ ≤ C ∧ ‖V n‖ ≤ C ∧
      ‖K' n‖ ≤ C ∧ ‖U' n‖ ≤ C ∧ ‖V' n‖ ≤ C) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ k a b : ℝ, |k| < δ → |a| < δ → |b| < δ →
      (z,((lam n)⁻¹*k) • K n+a • U n+b • V n) ∈ A.domain ∧
        (w n,k • K' n+a • U' n+b • V' n) ∈ A.domain := by
  obtain ⟨r,hr,hRad⟩ := A.product_velocity_radius
  obtain ⟨δ,hδ,hVel⟩ := horizon_uniform_exp_velocity_box (E:=SpaceTimeModel) hC hr
  refine ⟨δ,hδ,?_⟩
  have hGap : ∀ᶠ n in atTop, ‖w n-z‖ < r := by
    filter_upwards [hw.eventually (Metric.ball_mem_nhds z hr)] with n hn
    simpa only [Metric.mem_ball,dist_eq_norm] using hn
  filter_upwards [hB,hGap,tendsto_atTop.mp hlam 1] with n hB' hW hn1
  intro k a b hk ha hb
  have hinv : |(lam n)⁻¹| ≤ 1 := by
    have hp : 0 < lam n := zero_lt_one.trans_le hn1
    rw [abs_of_nonneg (inv_nonneg.mpr hp.le),inv_eq_one_div]
    exact (div_le_one hp).2 hn1
  have hV1 := hVel (K n) (U n) (V n) k a b (lam n)⁻¹ hB'.1 hB'.2.1 hB'.2.2.1 hinv hk ha hb
  have hV2 := hVel (K' n) (U' n) (V' n) k a b 1 hB'.2.2.2.1 hB'.2.2.2.2.1 hB'.2.2.2.2.2
    (by norm_num) hk ha hb
  exact ⟨hRad z (by simpa using hr) _ hV1,hRad (w n) hW _ (by simpa only [one_mul] using hV2)⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_boost_open_box_eventually_in_domain

