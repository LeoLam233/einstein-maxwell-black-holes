import TOD6_HORIZON_SCREEN_TRACE_IMMERSION
import TOD6_HORIZON_ACTUAL_SCREEN_C1_GERM_R4

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
set_option maxRecDepth 2900
set_option maxHeartbeats 700000

theorem horizon_zero_trace_covariant_derivative_on_actual_immersion
    (G : Cov2) (X : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    (x a : SpaceModel) (U₀ V₀ : SpaceTimeModel) (κ : ℝ)
    (hX : ContDiffAt ℝ (1+1) X x) (hk : ContDiffAt ℝ (1+1) k (X x))
    (hM : MetricConnectionAt G (X x)) (hNear : ∀ᶠ y in 𝓝 (X x), MetricConnectionAt G y)
    (hFrame : LightScreen (chartB G (X x)) (k (X x)) U₀ V₀)
    (hRef : chartB G (X x) (k (X x)) (eAxis 0) ≠ 0)
    (hTan : fderiv ℝ X x a = k (X x))
    (hNull : ∀ᶠ y in 𝓝 x, chartB G (X y) (k (X y)) (k (X y)) = 0)
    (hA : chartCovariantVectorSlot G k (X x) (k (X x)) = κ • k (X x))
    (hExp : ∀ᶠ y in 𝓝 x, ∀ U V : SpaceTimeModel,
      LightScreen (chartB G (X y)) (k (X y)) U V →
      chartB G (X y) U (chartCovariantVectorSlot G k (X y) U) +
      chartB G (X y) V (chartCovariantVectorSlot G k (X y) V) = 0)
    (hSelf : ∀ u v, chartB G (X x) (chartCovariantVectorSlot G k (X x) u) v =
      chartB G (X x) (chartCovariantVectorSlot G k (X x) v) u) :
    chartB G (X x) U₀ (normChartNablaTwo G k (X x) (k (X x)) U₀) +
      chartB G (X x) V₀ (normChartNablaTwo G k (X x) (k (X x)) V₀) = 0 := by
  let A := chartCovariantVectorSlot G k
  have hSnear : ∀ᶠ s in 𝓝 x,
      chartB G (X s) (k (X s)) (k (X s)) = 0 ∧
      ∀ u v, chartB G (X s) u v = chartB G (X s) v u :=
    (hNull.and (hX.continuousAt.tendsto.eventually hNear)).mono (fun s hs => ⟨hs.1,hs.2.symm⟩)
  obtain ⟨U,V,hU,hV,hU₀,hV₀,hScr⟩ := horizon_actual_screen_C1_germ
    (chartB G ∘ X) (k ∘ X) ((hM.B.comp x hX).of_le (by norm_num))
    ((hk.comp x hX).of_le (by norm_num)) hSnear hFrame hRef
  have hTheta : ∀ᶠ s in 𝓝 x,
      chartB G (X s) (U s) (A (X s) (U s)) +
      chartB G (X s) (V s) (A (X s) (V s)) = 0 := by
    filter_upwards [hExp,hScr] with s hs hss
    exact hs (U s) (V s) hss
  have hD := horizon_covariant_screen_trace_derivative_through_immersion G X k x a U V κ
    hM hNear hk (hX.differentiableAt (by norm_num)) hTan (hU.differentiableAt (by norm_num))
    (hV.differentiableAt (by norm_num)) hScr hNull.self_of_nhds hRef hA hSelf hTheta
  rw [hU₀,hV₀] at hD
  exact hD

end
end EMClassification
#print axioms EMClassification.horizon_zero_trace_covariant_derivative_on_actual_immersion
