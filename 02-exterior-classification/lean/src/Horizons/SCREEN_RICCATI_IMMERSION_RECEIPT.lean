import TOD6_HORIZON_SCREEN_RICCATI_RECEIPT
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 2500
theorem horizon_screen_riccati_receipt_on_actual_immersion
    (G : Cov2) (X : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    (κ : SpaceTimeModel → ℝ) (x : SpaceModel) (U₀ V₀ : SpaceTimeModel)
    (hX : ContDiffAt ℝ (1+1) X x) (hk : ContDiffAt ℝ (1+1) k (X x))
    (hκ : DifferentiableAt ℝ κ (X x))
    (hM : MetricConnectionAt G (X x)) (hNear : ∀ᶠ y in 𝓝 (X x), MetricConnectionAt G y)
    (hFrame : LightScreen (chartB G (X x)) (k (X x)) U₀ V₀)
    (hRef : chartB G (X x) (k (X x)) (eAxis 0) ≠ 0)
    (hTan : ∀ v, chartB G (X x) (k (X x)) v = 0 → ∃ a, fderiv ℝ X x a = v)
    (hAcc : ∀ᶠ y in 𝓝 x, chartB G (X y) (k (X y)) (k (X y)) = 0 ∧
      chartCovariantVectorSlot G k (X y) (k (X y)) = κ (X y) • k (X y))
    (hExp : ∀ᶠ y in 𝓝 x, ∀ U V : SpaceTimeModel,
      LightScreen (chartB G (X y)) (k (X y)) U V →
      chartB G (X y) U (chartCovariantVectorSlot G k (X y) U) +
      chartB G (X y) V (chartCovariantVectorSlot G k (X y) V) = 0)
    (hSelf : ∀ u v, chartB G (X x) (chartCovariantVectorSlot G k (X x) u) v =
      chartB G (X x) (chartCovariantVectorSlot G k (X x) v) u)
    (hRic : 0 ≤ (fun i => k (X x) i) ⬝ᵥ (Matrix.of (ricci G (X x)) *ᵥ fun j => k (X x) j)) : HorizonScreenRiccatiReceipt G k (X x) U₀ V₀ (κ (X x)) := by
  have hXd := hX.differentiableAt (by norm_num)
  have hn := hAcc.self_of_nhds.1
  have hA := hAcc.self_of_nhds.2
  refine {
    M := hM, near := hNear, smoothK := hk, screen := hFrame, null := hn, vertical := hRef,
    acc := hA, selfAdjoint := hSelf, ricciNonnegative := hRic, accSlot := ?_,
    diffTrace := ?_, traceZero := hExp.self_of_nhds U₀ V₀ hFrame }
  · intro w hw
    obtain ⟨d,hd⟩ := hTan w hw
    have hAccGerm : ∀ᶠ s in 𝓝 x, chartCovariantVectorSlot G k (X s) (k (X s)) =
        κ (X s) • k (X s) := hAcc.mono (fun _ hs => hs.2)
    exact horizon_pregeodesic_acceleration_on_immersion_slot G X k κ x d w
      hM hNear hk hXd hd hκ hw hAccGerm
  · obtain ⟨d,hd⟩ := hTan (k (X x)) hn
    have hNull : ∀ᶠ s in 𝓝 x, chartB G (X s) (k (X s)) (k (X s)) = 0 :=
      hAcc.mono (fun _ hs => hs.1)
    exact horizon_zero_trace_covariant_derivative_on_actual_immersion G X k x d U₀ V₀
      (κ (X x)) hX hk hM hNear hFrame hRef hd hNull hA hExp hSelf

end
end EMClassification
#print axioms EMClassification.horizon_screen_riccati_receipt_on_actual_immersion
