import TOD6_HORIZON_FRAME_EVENTUAL_BOUND_FINITE
import TOD6_HORIZON_BOOST_COMMON_LIMIT_DOMAIN_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- True common parameter box from convergence of the six physical
vectors. The shared bound is closed, so it also controls each limit. -/
theorem horizon_boost_box_of_frame_convergence
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) {w : ℕ → SpaceTimeModel}
    (hw : Tendsto w atTop (𝓝 z))
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {K U V K' U' V' : ℕ → SpaceTimeModel}
    {K₀ U₀ V₀ K'₀ U'₀ V'₀ : SpaceTimeModel}
    (hK : Tendsto K atTop (𝓝 K₀)) (hU : Tendsto U atTop (𝓝 U₀))
    (hV : Tendsto V atTop (𝓝 V₀)) (hK' : Tendsto K' atTop (𝓝 K'₀))
    (hU' : Tendsto U' atTop (𝓝 U'₀)) (hV' : Tendsto V' atTop (𝓝 V'₀)) :
    ∃ δ > 0, (∀ᶠ n in atTop, ∀ x : SpaceModel, (∀ i, |x i| < δ) →
      (z,horizonScreenParameterCLM ((lam n)⁻¹ • K n) (U n) (V n) x) ∈ A.domain ∧
      (w n,horizonScreenParameterCLM (K' n) (U' n) (V' n) x) ∈ A.domain) ∧
      ∀ x : SpaceModel, (∀ i, |x i| < δ) →
        (z,horizonScreenParameterCLM 0 U₀ V₀ x) ∈ A.domain ∧
        (z,horizonScreenParameterCLM K'₀ U'₀ V'₀ x) ∈ A.domain := by
  let f := fun n : ℕ => ![K n,U n,V n,K' n,U' n,V' n]
  let f₀ := ![K₀,U₀,V₀,K'₀,U'₀,V'₀]
  have hf (i : Fin 6) : Tendsto (fun n => f n i) atTop (𝓝 (f₀ i)) := by
    fin_cases i
    exacts [hK,hU,hV,hK',hU',hV']
  obtain ⟨Q,hQ,hN⟩ := horizon_eventually_bounded_finite_frames f f₀ hf
  have hB₀ (i : Fin 6) : ‖f₀ i‖ ≤ Q :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hf i)) (hN.mono fun _ hn => hn i)
  apply horizon_boost_common_limit_domain A hw hlam K U V K' U' V' U₀ V₀ K'₀ U'₀ V'₀ hQ.le
  · filter_upwards [hN] with n hn
    exact ⟨hn 0,hn 1,hn 2,hn 3,hn 4,hn 5⟩
  · exact ⟨hB₀ 1,hB₀ 2,hB₀ 3,hB₀ 4,hB₀ 5⟩

end
end EMClassification
#print axioms EMClassification.horizon_boost_box_of_frame_convergence
