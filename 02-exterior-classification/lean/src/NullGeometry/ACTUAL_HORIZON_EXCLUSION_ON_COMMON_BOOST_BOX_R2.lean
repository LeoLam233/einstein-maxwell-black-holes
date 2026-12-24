import TOD6_ACTUAL_HORIZON_BOOST_LIMIT_EXCLUSION
import TOD6_HORIZON_EXP_SCREEN_PARAMETER_CLM_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_horizon_exclusion_on_common_boost_box
    (xFar : SpaceModel) (hFar : H.R < ‖xFar‖) (p : M) {O : Set SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O (extChartAt STModel p p))
    (hO : O ⊆ (extChartAt STModel p).target)
    (hAbove : ∀ y ∈ O, (extChartAt STModel p).symm y ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) (hR : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p))
    (lam : ℕ → ℝ) (hLam : Tendsto lam atTop atTop)
    (L : ℕ → SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (K U V K' U' V' : ℕ → SpaceTimeModel)
    (K₀ U₀ V₀ K'₀ U'₀ V'₀ : SpaceTimeModel)
    (hK : Tendsto K atTop (𝓝 K₀)) (hU : Tendsto U atTop (𝓝 U₀))
    (hV : Tendsto V atTop (𝓝 V₀)) (hK' : Tendsto K' atTop (𝓝 K'₀))
    (hU' : Tendsto U' atTop (𝓝 U'₀)) (hV' : Tendsto V' atTop (𝓝 V'₀))
    (hPhase : ∀ᶠ n in atTop,
      (L n).toContinuousLinearMap =
        fderiv ℝ (H.stationWrite (τ n) p p) (extChartAt STModel p p) ∧
      ∀ k a b : ℝ, (L n).symm (k • K' n+a • U' n+b • V' n) =
        ((lam n)⁻¹*k) • K n+a • U n+b • V n)
    (Ω : Set SpaceModel) :
    let e := extChartAt STModel p
    let w := fun n => e (H.flow.eval (τ n) p)
    let z := e p
    let P := fun n => horizonScreenParameterCLM ((lam n)⁻¹ • K n) (U n) (V n)
    let P' := fun n => horizonScreenParameterCLM (K' n) (U' n) (V' n)
    let P₀ := horizonScreenParameterCLM 0 U₀ V₀
    let P'₀ := horizonScreenParameterCLM K'₀ U'₀ V'₀
    (∀ᶠ n in atTop, ∀ x ∈ Ω, (z,P n x) ∈ A.domain ∧ (w n,P' n x) ∈ A.domain) →
    (∀ x ∈ Ω, (z,P₀ x) ∈ A.domain ∧ (z,P'₀ x) ∈ A.domain) →
    ∀ x ∈ Ω, e.symm (A.exp (z,P'₀ x)) ∉ H.outside := by
  dsimp only
  intro hDom hLim x hx
  have hInv := hPhase.mono (fun n hn => hn.2 (x 0) (x 1) (x 2))
  have h := H.actual_horizon_boost_limit_not_outside xFar hFar p A hO hAbove
    hτ hLam hR L (hPhase.mono fun _ hn => hn.1)
    hK hU hV hK' hU' hV' (x 0) (x 1) (x 2) hInv
  simp only [horizonScreenParameterCLM_read] at hDom hLim ⊢
  simp only [smul_zero,zero_add,smul_smul] at hDom hLim
  apply h (hLim x hx).1 (hLim x hx).2
  filter_upwards [hDom] with n hn
  exact ⟨by simpa only [mul_comm ((lam n)⁻¹) (x 0)] using (hn x hx).1,(hn x hx).2⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_exclusion_on_common_boost_box
