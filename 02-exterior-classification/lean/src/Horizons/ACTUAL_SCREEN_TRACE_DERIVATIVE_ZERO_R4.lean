import TOD4_RAYCHAUDHURI_SAME_NORMAL_R4
import TOD6_HORIZON_SCREEN_TRACE_FRAME_CANCELLATION

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
open Tod4
noncomputable section

theorem horizon_actual_screen_slot_along_curve
    (G : Cov2) (k : SpaceTimeModel → SpaceTimeModel) {x : SpaceTimeModel}
    (hM : MetricConnectionAt G x) (hN : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (hk : ContDiffAt ℝ (1+1) k x)
    (c U : ℝ → SpaceTimeModel) (hc₀ : c 0 = x) (hc : HasDerivAt c (k x) 0)
    (hU : DifferentiableAt ℝ U 0) :
    let B := chartB G x
    let A := chartCovariantVectorSlot G k
    let u := U 0
    let U' := deriv U 0 + chartGamma G x (k x) u
    HasDerivAt (fun t => chartB G (c t) (U t) (A (c t) (U t)))
      (B U' (A x u)+B u (normChartNablaTwo G k x (k x) u)+B u (A x U')) 0 := by
  dsimp only
  let B := chartB G x
  let A := chartCovariantVectorSlot G k
  let u := U 0
  let U' := deriv U 0 + chartGamma G x (k x) u
  have hA := chartCovariantVectorSlot_differentiable G k x hM hN hk
  have hDU := hU.hasDerivAt
  have hDUA := (hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm).clm_apply hDU
  have h := hM.pair_deriv hc hc₀ hDU hDUA
  simp only [Function.comp_apply,hc₀] at h
  apply h.congr_deriv
  rw [← actualNablaTwoAtDirection_reads G k x (k x) u hA]
  unfold actualNablaTwoAtDirection
  simp only [u,sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_add,map_sub]
  ring

set_option maxHeartbeats 450000 in
theorem horizon_actual_covariant_screen_trace_derivative_zero
    (G : Cov2) (k : SpaceTimeModel → SpaceTimeModel) {x : SpaceTimeModel}
    (hM : MetricConnectionAt G x) (hN : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (hk : ContDiffAt ℝ (1+1) k x)
    (c U V : ℝ → SpaceTimeModel) (hc₀ : c 0 = x) (hc : HasDerivAt c (k x) 0)
    (hU : DifferentiableAt ℝ U 0) (hV : DifferentiableAt ℝ V 0)
    (hScr : ∀ᶠ t in 𝓝 0, LightScreen (chartB G (c t)) (k (c t)) (U t) (V t))
    (κ : ℝ) :
    let B := chartB G x
    let A := chartCovariantVectorSlot G k
    B (k x) (k x) = 0 → B (k x) (eAxis 0) ≠ 0 → A x (k x) = κ • k x →
    (∀ a b, B (A x a) b = B (A x b) a) →
    ((fun t => chartB G (c t) (U t) (A (c t) (U t)) +
      chartB G (c t) (V t) (A (c t) (V t))) =ᶠ[𝓝 0] 0) →
    B (U 0) (normChartNablaTwo G k x (k x) (U 0)) +
      B (V 0) (normChartNablaTwo G k x (k x) (V 0)) = 0 := by
  dsimp only
  intro hkk hkt hAk hSelf hΘ
  let B := chartB G x
  let A := chartCovariantVectorSlot G k
  let U' := deriv U 0 + chartGamma G x (k x) (U 0)
  let V' := deriv V 0 + chartGamma G x (k x) (V 0)
  have hS₀ : LightScreen B (k x) (U 0) (V 0) := by
    have h := hScr.self_of_nhds
    rwa [hc₀] at h
  have hK := (hk.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hc hc₀.symm
  have hKU := hM.pair_deriv hc hc₀ hK hU.hasDerivAt
  have hKV := hM.pair_deriv hc hc₀ hK hV.hasDerivAt
  have hUU := hM.pair_deriv hc hc₀ hU.hasDerivAt hU.hasDerivAt
  have hVV := hM.pair_deriv hc hc₀ hV.hasDerivAt hV.hasDerivAt
  have hUV := hM.pair_deriv hc hc₀ hU.hasDerivAt hV.hasDerivAt
  have z0 : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 0 := hasDerivAt_const _ _
  have z1 : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 0 := hasDerivAt_const _ _
  have hKU₀ := hKU.unique (z0.congr_of_eventuallyEq (hScr.mono fun _ hs => hs.kX))
  have hKV₀ := hKV.unique (z0.congr_of_eventuallyEq (hScr.mono fun _ hs => hs.kY))
  have hUU₀ := hUU.unique (z1.congr_of_eventuallyEq (hScr.mono fun _ hs => hs.XX))
  have hVV₀ := hVV.unique (z1.congr_of_eventuallyEq (hScr.mono fun _ hs => hs.YY))
  have hUV₀ := hUV.unique (z0.congr_of_eventuallyEq (hScr.mono fun _ hs => hs.XY))
  simp only [Function.comp_apply,hc₀] at hKU₀ hKV₀
  change B (A x (k x)) (U 0)+B (k x) U' = 0 at hKU₀
  change B (A x (k x)) (V 0)+B (k x) V' = 0 at hKV₀
  rw [hAk,map_smul,smul_apply,hS₀.kX,smul_zero,zero_add] at hKU₀
  rw [hAk,map_smul,smul_apply,hS₀.kY,smul_zero,zero_add] at hKV₀
  change B U' (U 0)+B (U 0) U' = 0 at hUU₀
  change B V' (V 0)+B (V 0) V' = 0 at hVV₀
  change B U' (V 0)+B (U 0) V' = 0 at hUV₀
  rw [hM.symm U' (U 0)] at hUU₀
  rw [hM.symm V' (V 0)] at hVV₀
  rw [hM.symm U' (V 0)] at hUV₀
  have hCancel := horizon_screen_frame_trace_derivative_cancels B (k x) (U 0) (V 0) U' V'
    hS₀ hM.symm hkk hkt (A x).toLinearMap κ hAk hSelf hKU₀ hKV₀ (by linarith only [hUU₀])
    (by linarith only [hVV₀]) hUV₀
  have hD := (horizon_actual_screen_slot_along_curve G k hM hN hk c U hc₀ hc hU).add
    (horizon_actual_screen_slot_along_curve G k hM hN hk c V hc₀ hc hV)
  have h0 := hD.unique (z0.congr_of_eventuallyEq hΘ)
  change B U' (A x (U 0))+B (U 0) (normChartNablaTwo G k x (k x) (U 0))+
    B (U 0) (A x U')+(B V' (A x (V 0))+
      B (V 0) (normChartNablaTwo G k x (k x) (V 0))+B (V 0) (A x V')) = 0 at h0
  change B (U 0) (A x U')+B U' (A x (U 0))+B (V 0) (A x V')+B V' (A x (V 0)) = 0 at hCancel
  change B (U 0) (normChartNablaTwo G k x (k x) (U 0)) +
    B (V 0) (normChartNablaTwo G k x (k x) (V 0)) = 0
  linarith only [h0,hCancel]

end
end EMClassification
#print axioms EMClassification.horizon_actual_screen_slot_along_curve
#print axioms EMClassification.horizon_actual_covariant_screen_trace_derivative_zero
