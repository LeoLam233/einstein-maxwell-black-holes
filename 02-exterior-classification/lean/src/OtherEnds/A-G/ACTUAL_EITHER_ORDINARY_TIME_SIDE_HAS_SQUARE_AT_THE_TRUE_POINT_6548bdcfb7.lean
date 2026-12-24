import TOD6_HORIZON_GENERATOR_ACTUAL_SAME_ORDINARY_STATIONARY_BARRIER_R2
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- The norm barrier uses the same stationary field T also on the
original past sheet, by actual reversal of time and of the symmetry. -/
theorem ClassificationInput.other_end_actual_either_ordinary_original_horizon_has_nonnegative_same_stationary_square
    (H : ClassificationInput (M:=M) (S:=S)) (q : M)
    (ho : (q∈H.HplusClosed ∧ q∈chronoFuture H.g H.timeDirection H.saturatedEnd) ∨
      (q∈H.HminusClosed ∧ q∈chronoPast H.g H.timeDirection H.saturatedEnd)) :
    0≤H.g q (H.T q) (H.T q) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  rcases ho with ⟨hf,hp⟩|⟨hp,hf⟩
  · exact H.original_ordinary_future_horizon_stationary_square_nonnegative hf hp
  · let J := H.horizonTimeReverse
    have hJ : q∈J.HplusClosed := H.horizonTimeReverse_future_horizon.symm ▸ hp
    have hC : q∈chronoFuture J.g J.timeDirection J.saturatedEnd := H.horizonTimeReverse_chronoFuture.symm ▸ hf
    have h := J.original_ordinary_future_horizon_stationary_square_nonnegative hJ hC
    change 0≤H.g q (-H.T q) (-H.T q) at h
    simpa only [map_neg,neg_apply,neg_neg] using h

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_either_ordinary_original_horizon_has_nonnegative_same_stationary_square
