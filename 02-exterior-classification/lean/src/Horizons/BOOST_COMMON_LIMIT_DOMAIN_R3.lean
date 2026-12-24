import TOD6_ACTUAL_BOOST_STATES_DOMAIN_UNIFORM_R3
import TOD6_HORIZON_EXP_SCREEN_PARAMETER_CLM_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- One actual common parameter box covers both eventual families
and both limit families. Strict membership at the limit follows
from an independent bound on limiting frame vectors, not from
passing an open-set membership to a limit. -/
theorem horizon_boost_common_limit_domain
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) {w : ℕ → SpaceTimeModel}
    (hw : Tendsto w atTop (𝓝 z))
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    (K U V K' U' V' : ℕ → SpaceTimeModel)
    (U₀ V₀ K'₀ U'₀ V'₀ : SpaceTimeModel)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ᶠ n in atTop, ‖K n‖ ≤ C ∧ ‖U n‖ ≤ C ∧ ‖V n‖ ≤ C ∧
      ‖K' n‖ ≤ C ∧ ‖U' n‖ ≤ C ∧ ‖V' n‖ ≤ C)
    (hB₀ : ‖U₀‖ ≤ C ∧ ‖V₀‖ ≤ C ∧ ‖K'₀‖ ≤ C ∧ ‖U'₀‖ ≤ C ∧ ‖V'₀‖ ≤ C) :
    ∃ δ > 0, (∀ᶠ n in atTop, ∀ x : SpaceModel, (∀ i, |x i| < δ) →
      (z,horizonScreenParameterCLM ((lam n)⁻¹ • K n) (U n) (V n) x) ∈ A.domain ∧
      (w n,horizonScreenParameterCLM (K' n) (U' n) (V' n) x) ∈ A.domain) ∧
      ∀ x : SpaceModel, (∀ i, |x i| < δ) →
        (z,horizonScreenParameterCLM 0 U₀ V₀ x) ∈ A.domain ∧
        (z,horizonScreenParameterCLM K'₀ U'₀ V'₀ x) ∈ A.domain := by
  obtain ⟨δ₁,hδ₁,hN⟩ := horizon_actual_boost_open_box_eventually_in_domain A hw hlam
    K U V K' U' V' hC hB
  obtain ⟨r,hr,hRad⟩ := A.product_velocity_radius
  obtain ⟨δ₂,hδ₂,hVel⟩ := horizon_uniform_exp_velocity_box (E:=SpaceTimeModel) hC hr
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_ ,?_⟩
  · filter_upwards [hN] with n hn x hx
    specialize hn (x 0) (x 1) (x 2) ((hx 0).trans_le (min_le_left _ _))
      ((hx 1).trans_le (min_le_left _ _)) ((hx 2).trans_le (min_le_left _ _))
    simpa only [horizonScreenParameterCLM_read,smul_smul,mul_comm] using hn
  · intro x hx
    have hR (i : Fin 3) := (hx i).trans_le (min_le_right δ₁ δ₂)
    have hS := hVel (0:SpaceTimeModel) U₀ V₀ (x 0) (x 1) (x 2) 1
      (by simpa using hC) hB₀.1 hB₀.2.1 (by norm_num) (hR 0) (hR 1) (hR 2)
    have hT := hVel K'₀ U'₀ V'₀ (x 0) (x 1) (x 2) 1
      hB₀.2.2.1 hB₀.2.2.2.1 hB₀.2.2.2.2 (by norm_num) (hR 0) (hR 1) (hR 2)
    refine ⟨hRad z (by simpa using hr) _ ?_,hRad z (by simpa using hr) _ ?_⟩
    · simpa only [one_mul,horizonScreenParameterCLM_read] using hS
    · simpa only [one_mul,horizonScreenParameterCLM_read] using hT

end
end EMClassification
#print axioms EMClassification.horizon_boost_common_limit_domain

