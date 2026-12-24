import TOD6_ACTUAL_RETURN_DERIVATIVE_NO_LIMIT_R10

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

/-- The actual written stationary returns on an original future
horizon escape every norm bound, including along every subsequence. -/
theorem actual_horizon_return_derivative_norm_escape
    {p : M} (hp : p ∈ H.HplusClosed)
    (hI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (hP : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p)) :
    Tendsto (fun n => ‖fderiv ℝ (H.stationWrite (τ n) p p) (extChartAt STModel p p)‖)
      atTop atTop := by
  apply horizon_tendsto_norm_of_no_subsequence
  rintro ⟨L,σ,hσ,hL⟩
  exact H.actual_horizon_return_derivative_no_limit hp hI
    (hτ.comp hσ.tendsto_atTop) (hP.comp hσ.tendsto_atTop) hL

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_return_derivative_norm_escape

