import TOD6_ACTUAL_FUTURE_HORIZON_SAME_BOX_AREA_ZERO
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION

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

theorem actual_past_horizon_signed_box_and_zero_from_stationary_square_limit
    {x₀ : H.outside} (xFar : SpaceModel) (hFar : H.R < ‖xFar‖)
    (a₀ : ActualEndUnitSphere) (a : ℝ) (ha : a < 0)
    (hLim : Tendsto (fun X : SpaceModel =>
      H.g (H.selectedEnd.ι X) (H.T (H.selectedEnd.ι X)) (H.T (H.selectedEnd.ι X)))
       (Filter.comap (fun X : SpaceModel => ‖X‖) atTop) (𝓝 a))
    {p : M} (hp : p ∈ H.HminusClosed)
    (hpI : p ∈ chronoPast H.g H.timeDirection H.saturatedEnd) :
    let H' := H.horizonTimeReverse
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ Nonempty (H'.ActualHorizonGraphBox p V) ∧
      (∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ V → H'.actualNullAreaDistribution
          (chronoFuture H.g H.timeDirection H.saturatedEnd) φ = 0) := by
  dsimp only
  let H' := H.horizonTimeReverse
  let x₀' : H'.outside := ⟨x₀,by rw [H.horizonTimeReverse_outside]; exact x₀.property⟩
  have hp' : p ∈ H'.HplusClosed := by rw [H.horizonTimeReverse_future_horizon]; exact hp
  have hpI' : p ∈ chronoFuture H'.g H'.timeDirection H'.saturatedEnd := by
    rw [H.horizonTimeReverse_chronoFuture]
    exact hpI
  have hLim' : Tendsto (fun X : SpaceModel =>
      H'.g (H'.selectedEnd.ι X) (H'.T (H'.selectedEnd.ι X)) (H'.T (H'.selectedEnd.ι X)))
       (Filter.comap (fun X : SpaceModel => ‖X‖) atTop) (𝓝 a) := by
    rw [H.horizonTimeReverse_stationary_square]
    exact hLim
  have h := H'.actual_future_horizon_box_and_zero_from_stationary_square_limit
    (x₀:=x₀') xFar hFar a₀ a ha hLim' hp' hpI'
  rwa [H.horizonTimeReverse_chronoPast] at h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_past_horizon_signed_box_and_zero_from_stationary_square_limit
