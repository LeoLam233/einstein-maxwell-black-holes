import TOD6_ACTUAL_HORIZON_GEOMETRIC_GRAPH_BOX_R2
import TOD6_ACTUAL_OPEN_HORIZON_HOMOGENEOUS_GRAPH
import TOD6_ACTUAL_RAY_REGION_NORM_LIMIT

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_future_horizon_box_and_zero_from_stationary_square_limit
    {x₀ : H.outside} (xFar : SpaceModel) (hFar : H.R < ‖xFar‖)
    (a₀ : ActualEndUnitSphere) (a : ℝ) (ha : a < 0)
    (hLim : Tendsto (fun X : SpaceModel =>
      H.g (H.selectedEnd.ι X) (H.T (H.selectedEnd.ι X)) (H.T (H.selectedEnd.ι X)))
       (Filter.comap (fun X : SpaceModel => ‖X‖) atTop) (𝓝 a))
    {p : M} (hp : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ Nonempty (H.ActualHorizonGraphBox p V) ∧
      (∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ V → H.actualNullAreaDistribution
          (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0) := by
  obtain ⟨R,hR,hU⟩ := (H.rayRegion_open_eventually_of_physical_norm_limit a ha hLim).exists
  refine ⟨H.rayRegion R,hU,H.actual_open_future_horizon_in_rayRegion R hp hpI,
    H.actual_open_future_horizon_graph_box hU hp hpI,?_⟩
  intro φ hφ hK hS
  exact H.actualNullAreaDistribution_zero_on_open_ray_region (x₀:=x₀) xFar hFar
    (hR:=hR.far) hR a₀ hU hφ hK hS

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_future_horizon_box_and_zero_from_stationary_square_limit
