import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_FUTURE_ORDINARY_PHYSICAL_BUFFER_R4
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_visible_past_horizon_has_actual_exterior_physical_buffer
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hp : p ∈ H.HminusClosed) (hVis : p ∈ chronoPast H.g H.timeDirection H.saturatedEnd) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)), IsCompact K ∧
        OriginalExteriorSideGerm.point ⁻¹' W ⊆ K := by
  have hP : p ∈ H.horizonTimeReverse.HplusClosed := by rwa [H.horizonTimeReverse_future_horizon]
  have hI : p ∈ chronoFuture H.horizonTimeReverse.g H.horizonTimeReverse.timeDirection
    H.horizonTimeReverse.saturatedEnd := by rwa [H.horizonTimeReverse_chronoFuture]
  have h := H.horizonTimeReverse.original_visible_future_horizon_has_actual_exterior_physical_buffer hP hI
  rwa [H.horizonTimeReverse_outside] at h

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_visible_past_horizon_has_actual_exterior_physical_buffer