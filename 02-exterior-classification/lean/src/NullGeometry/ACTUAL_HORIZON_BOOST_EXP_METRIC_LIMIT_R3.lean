import TOD6_ACTUAL_HORIZON_EXP_PARAMETER_METRIC_LIMIT_R4
import TOD6_HORIZON_BOOST_SCREEN_LIMIT_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Both real exponential graphs converge in their induced metric
slots. The inverse source longitudinal tangent shrinks to zero,
so the entire limiting target tensor equals that of a map which
is independent of its first parameter. -/
theorem actual_horizon_boost_exp_metric_limit
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target)
    {w K U V K' U' V' : ℕ → SpaceTimeModel}
    {K₀ U₀ V₀ K'₀ U'₀ V'₀ : SpaceTimeModel}
    (hw : Tendsto w atTop (𝓝 z)) (hK : Tendsto K atTop (𝓝 K₀))
    (hU : Tendsto U atTop (𝓝 U₀)) (hV : Tendsto V atTop (𝓝 V₀))
    (hK' : Tendsto K' atTop (𝓝 K'₀)) (hU' : Tendsto U' atTop (𝓝 U'₀))
    (hV' : Tendsto V' atTop (𝓝 V'₀))
    {lam : ℕ → ℝ} (hLam : Tendsto lam atTop atTop)
    (x : SpaceModel) :
    let G := coordTensor H.g p
    let P := fun n => horizonScreenParameterCLM ((lam n)⁻¹ • K n) (U n) (V n)
    let P' := fun n => horizonScreenParameterCLM (K' n) (U' n) (V' n)
    let P₀ := horizonScreenParameterCLM 0 U₀ V₀
    let P'₀ := horizonScreenParameterCLM K'₀ U'₀ V'₀
    (∀ᶠ n in atTop, (z,P n x) ∈ A.domain ∧ (w n,P' n x) ∈ A.domain) →
    (z,P₀ x) ∈ A.domain → (z,P'₀ x) ∈ A.domain →
    (∀ᶠ n in atTop, ∀ a b,
      immersionMetric G (fun y => A.exp (w n,P' n y)) x a b =
      immersionMetric G (fun y => A.exp (z,P n y)) x a b) →
    ∀ a b, immersionMetric G (fun y => A.exp (z,P'₀ y)) x a b =
      immersionMetric G (fun y => A.exp (z,P₀ y)) x a b := by
  dsimp only
  intro hDom h₀ h'₀ hEq a b
  have hKs : Tendsto (fun n => (lam n)⁻¹ • K n) atTop (𝓝 0) := by
    simpa only [zero_smul] using (horizon_reciprocal_boost_tendsto_zero lam hLam).smul hK
  have hL := H.actual_horizon_exp_screen_parameter_metric_limit p A hO
    (show Tendsto (fun _ : ℕ => z) atTop (𝓝 z) from tendsto_const_nhds)
    hKs hU hV x (hDom.mono fun _ h => h.1) h₀ a b
  have hR := H.actual_horizon_exp_screen_parameter_metric_limit p A hO hw
    hK' hU' hV' x (hDom.mono fun _ h => h.2) h'₀ a b
  exact tendsto_nhds_unique hR (hL.congr' (hEq.mono fun _ h => (h a b).symm))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_boost_exp_metric_limit

