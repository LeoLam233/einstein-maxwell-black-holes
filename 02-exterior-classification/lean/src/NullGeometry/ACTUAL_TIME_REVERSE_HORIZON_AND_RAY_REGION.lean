import TOD6_ACTUAL_TIME_REVERSE_CLASSIFICATION_INPUT_R7
import DOC_SET_GEOMETRY_R2
import TOD6_ACTUAL_RAY_REGION_NORM_LIMIT

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem horizonTimeReverse_saturatedEnd :
    H.horizonTimeReverse.saturatedEnd = H.saturatedEnd :=
  horizon_saturation_reverse H.flow (endTail H.selectedEnd.ι H.R)

theorem horizonTimeReverse_chronoPast :
    chronoPast H.horizonTimeReverse.g H.horizonTimeReverse.timeDirection
      H.horizonTimeReverse.saturatedEnd = chronoFuture H.g H.timeDirection H.saturatedEnd := by
  rw [H.horizonTimeReverse_saturatedEnd]
  ext p
  change (∃ q ∈ H.saturatedEnd, Chronological H.g (fun x => -H.timeDirection x) p q) ↔
    ∃ q ∈ H.saturatedEnd, Chronological H.g H.timeDirection q p
  simp only [actualChronological_reverse_iff]

theorem horizonTimeReverse_chronoFuture :
    chronoFuture H.horizonTimeReverse.g H.horizonTimeReverse.timeDirection
      H.horizonTimeReverse.saturatedEnd = chronoPast H.g H.timeDirection H.saturatedEnd := by
  rw [H.horizonTimeReverse_saturatedEnd]
  ext p
  change (∃ q ∈ H.saturatedEnd, Chronological H.g (fun x => -H.timeDirection x) q p) ↔
    ∃ q ∈ H.saturatedEnd, Chronological H.g H.timeDirection p q
  simp only [actualChronological_reverse_iff]

theorem horizonTimeReverse_future_horizon :
    H.horizonTimeReverse.HplusClosed = H.HminusClosed :=
  congrArg frontier H.horizonTimeReverse_chronoPast

theorem horizonTimeReverse_stationary_square :
    (fun X : SpaceModel => H.horizonTimeReverse.g
      (H.horizonTimeReverse.selectedEnd.ι X)
      (H.horizonTimeReverse.T (H.horizonTimeReverse.selectedEnd.ι X))
      (H.horizonTimeReverse.T (H.horizonTimeReverse.selectedEnd.ι X))) =
    fun X : SpaceModel => H.g (H.selectedEnd.ι X) (H.T (H.selectedEnd.ι X))
      (H.T (H.selectedEnd.ι X)) := by
  funext x
  change H.g (H.selectedEnd.ι x) (-H.T (H.selectedEnd.ι x)) (-H.T (H.selectedEnd.ι x)) = _
  simp only [map_neg,neg_apply,neg_neg]

theorem horizonTimeReverse_rayRegion_open_eventually_of_physical_norm_limit
    (a : ℝ) (ha : a < 0)
    (hLim : Tendsto (fun X : SpaceModel =>
      H.g (H.selectedEnd.ι X) (H.T (H.selectedEnd.ι X)) (H.T (H.selectedEnd.ι X)))
      (Filter.comap (fun X : SpaceModel => ‖X‖) atTop) (𝓝 a)) :
    ∀ᶠ R : ℝ in atTop, H.horizonTimeReverse.GoodSphere R ∧
      IsOpen (H.horizonTimeReverse.rayRegion R) := by
  apply H.horizonTimeReverse.rayRegion_open_eventually_of_physical_norm_limit a ha
  rw [H.horizonTimeReverse_stationary_square]
  exact hLim

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizonTimeReverse_future_horizon
#print axioms EMClassification.ClassificationInput.horizonTimeReverse_rayRegion_open_eventually_of_physical_norm_limit
