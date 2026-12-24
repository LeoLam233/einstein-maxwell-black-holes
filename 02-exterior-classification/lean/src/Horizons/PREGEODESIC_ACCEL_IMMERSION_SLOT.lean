import TOD6_HORIZON_ACTUAL_PREGEODESIC_TANGENT_DERIVATIVE_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_pregeodesic_acceleration_on_immersion_slot
    (G : Cov2) (X : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    (κ : SpaceTimeModel → ℝ) (x a : SpaceModel) (w : SpaceTimeModel)
    (hM : MetricConnectionAt G (X x)) (hNear : ∀ᶠ y in 𝓝 (X x), MetricConnectionAt G y)
    (hK : ContDiffAt ℝ (1+1) k (X x))
    (hX : DifferentiableAt ℝ X x) (ha : fderiv ℝ X x a = w)
    (hκ : DifferentiableAt ℝ κ (X x)) (hw : chartB G (X x) (k (X x)) w = 0)
    (hAccGerm : ∀ᶠ y in 𝓝 x, chartCovariantVectorSlot G k (X y) (k (X y)) = κ (X y) • k (X y)) :
    chartB G (X x) w (chartCovariantVectorSlot G (fun y => chartCovariantVectorSlot G k y (k y)) (X x) w) =
      κ (X x) * chartB G (X x) w (chartCovariantVectorSlot G k (X x) w) := by
  let γ := fun t : ℝ => x+t • a
  have hγ₀ : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ a 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  let c := X ∘ γ
  have hc₀ : c 0 = X x := congrArg X hγ₀
  have hc : HasDerivAt c w 0 := by
    rw [← ha]
    exact hX.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
  have hT : Tendsto γ (𝓝 0) (𝓝 x) := hγ₀ ▸ hγ.continuousAt.tendsto
  have hAcc : (fun y => chartCovariantVectorSlot G k y (k y)) ∘ c =ᶠ[𝓝 0]
      fun t => κ (c t) • k (c t) := hT.eventually hAccGerm
  have hκ₀ : DifferentiableAt ℝ κ (c 0) := by rwa [hc₀]
  have hPw := (hM.symm w _).trans hw
  simpa only [Function.comp_apply,hc₀] using
    horizon_pregeodesic_acceleration_tangent_slot G k hM hNear hK c hc₀ hc (κ ∘ c)
      (hκ₀.comp 0 hc.differentiableAt) hPw hAcc

end
end EMClassification
#print axioms EMClassification.horizon_pregeodesic_acceleration_on_immersion_slot
