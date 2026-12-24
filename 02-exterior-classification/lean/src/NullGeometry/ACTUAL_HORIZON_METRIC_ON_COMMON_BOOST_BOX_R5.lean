import TOD6_ACTUAL_HORIZON_BOOST_GERM_METRIC_R4
import TOD6_ACTUAL_HORIZON_BOOST_EXP_METRIC_LIMIT_R3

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

theorem actual_horizon_metric_on_common_boost_box
    (p : M) {O : Set SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O (extChartAt STModel p p))
    (hO : O ⊆ (extChartAt STModel p).target)
    (τ : ℕ → ℝ) (hR : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p))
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
    (Ω : Set SpaceModel) (hΩ : IsOpen Ω) :
    let e := extChartAt STModel p
    let w := fun n => e (H.flow.eval (τ n) p)
    let z := e p
    let P := fun n => horizonScreenParameterCLM ((lam n)⁻¹ • K n) (U n) (V n)
    let P' := fun n => horizonScreenParameterCLM (K' n) (U' n) (V' n)
    let P₀ := horizonScreenParameterCLM 0 U₀ V₀
    let P'₀ := horizonScreenParameterCLM K'₀ U'₀ V'₀
    (∀ᶠ n in atTop, ∀ x ∈ Ω, (z,P n x) ∈ A.domain ∧ (w n,P' n x) ∈ A.domain) →
    (∀ x ∈ Ω, (z,P₀ x) ∈ A.domain ∧ (z,P'₀ x) ∈ A.domain) →
    ∀ x ∈ Ω, ∀ a b, immersionMetric (coordTensor H.g p)
        (fun y => A.exp (z,P'₀ y)) x a b =
      immersionMetric (coordTensor H.g p) (fun y => A.exp (z,P₀ y)) x a b := by
  dsimp only
  intro hDom hLim x hx
  let e := extChartAt STModel p
  have he : p ∈ e.source := mem_extChartAt_source p
  have hChart : ∀ᶠ n in atTop, H.flow.eval (τ n) p ∈ e.source :=
    hR.eventually ((isOpen_extChartAt_source p).mem_nhds he)
  have hw : Tendsto (fun n => e (H.flow.eval (τ n) p)) atTop (𝓝 (e p)) :=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds he)).tendsto.comp hR
  apply H.actual_horizon_boost_exp_metric_limit p A hO hw hK hU hV hK' hU' hV' hLam x
  · exact hDom.mono (fun n hn => hn x hx)
  · exact (hLim x hx).1
  · exact (hLim x hx).2
  · filter_upwards [hDom,hPhase,hChart] with n hn hh he'
    apply H.actual_horizon_boost_germ_metric p (τ n) A hO he' (L n) hh.1
      (K n) (U n) (V n) (K' n) (U' n) (V' n) ((lam n)⁻¹) hh.2 x
    exact Filter.mem_of_superset (hΩ.mem_nhds hx) (fun y hy => hn y hy)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_metric_on_common_boost_box
