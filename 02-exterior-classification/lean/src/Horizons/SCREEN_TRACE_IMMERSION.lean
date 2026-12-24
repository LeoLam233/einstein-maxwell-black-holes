import TOD6_HORIZON_ACTUAL_SCREEN_TRACE_DERIVATIVE_ZERO_R4

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_covariant_screen_trace_derivative_through_immersion
    (G : Cov2) (X : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    (x a : SpaceModel) (U V : SpaceModel → SpaceTimeModel) (κ : ℝ)
    (hM : MetricConnectionAt G (X x)) (hN : ∀ᶠ y in 𝓝 (X x), MetricConnectionAt G y)
    (hK : ContDiffAt ℝ (1+1) k (X x))
    (hX : DifferentiableAt ℝ X x) (ha : fderiv ℝ X x a = k (X x))
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (hS : ∀ᶠ y in 𝓝 x, LightScreen (chartB G (X y)) (k (X y)) (U y) (V y))
    (hNull : chartB G (X x) (k (X x)) (k (X x)) = 0)
    (hRef : chartB G (X x) (k (X x)) (eAxis 0) ≠ 0)
    (hAcc : chartCovariantVectorSlot G k (X x) (k (X x)) = κ • k (X x))
    (hSelf : ∀ u v, chartB G (X x) (chartCovariantVectorSlot G k (X x) u) v =
      chartB G (X x) (chartCovariantVectorSlot G k (X x) v) u)
    (hΘ : ∀ᶠ y in 𝓝 x, chartB G (X y) (U y) (chartCovariantVectorSlot G k (X y) (U y)) +
      chartB G (X y) (V y) (chartCovariantVectorSlot G k (X y) (V y)) = 0) :
    chartB G (X x) (U x) (normChartNablaTwo G k (X x) (k (X x)) (U x)) +
      chartB G (X x) (V x) (normChartNablaTwo G k (X x) (k (X x)) (V x)) = 0 := by
  let γ := fun t : ℝ => x+t • a
  have hγ₀ : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ a 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  have hTγ : Tendsto γ (𝓝 0) (𝓝 x) := hγ₀ ▸ hγ.continuousAt.tendsto
  let c := X ∘ γ
  have hc₀ : c 0 = X x := congrArg X hγ₀
  have hc : HasDerivAt c (k (X x)) 0 := by
    rw [← ha]
    exact hX.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
  have hDU : DifferentiableAt ℝ (U ∘ γ) 0 :=
    (hγ₀.symm ▸ hU).comp 0 hγ.differentiableAt
  have hDV : DifferentiableAt ℝ (V ∘ γ) 0 :=
    (hγ₀.symm ▸ hV).comp 0 hγ.differentiableAt
  have hD := horizon_actual_covariant_screen_trace_derivative_zero G k hM hN hK c
    (U ∘ γ) (V ∘ γ) hc₀ hc hDU hDV (hTγ.eventually hS) κ
    hNull hRef hAcc hSelf (hTγ.eventually hΘ)
  simpa only [Function.comp_apply,hγ₀] using hD

end
end EMClassification
#print axioms EMClassification.horizon_covariant_screen_trace_derivative_through_immersion
