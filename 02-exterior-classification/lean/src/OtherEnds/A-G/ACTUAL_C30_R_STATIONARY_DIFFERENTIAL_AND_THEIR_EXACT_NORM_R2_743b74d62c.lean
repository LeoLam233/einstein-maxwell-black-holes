import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_FUTURE_TIMELIKE_OBSERVERS_TEST_THE_SAME_ORIGINAL_CAUSAL_TIME_ORIENTATION_FOR_EVERY_VECTOR_IN_THE_CLOSED_LIGHT_CONE_R2
import DOC_ORIGINAL_STATIONARY_CHRONOLOGY
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_original_stationary_differential_preserves_the_true_future_null_cone_of_every_original_physical_generator_including_its_exact_null_quadratic_equality
    (H:ClassificationInput (M:=M) (S:=S)) (t:ℝ) (p:M) (k:TVec p)
    (ca:FutureCausal H.g H.timeDirection p k):
    let q:=H.flow.eval t p
    let A:=mfderiv STModel STModel (H.flow.eval t) p
    FutureCausal H.g H.timeDirection q (A k) ∧ H.g q (A k) (A k)=H.g p k k:=by
  intro q A
  let V:=H.timeDirection p
  have v:FutureTimelike H.g H.timeDirection p V:=⟨H.timelike_direction p,H.timelike_direction p⟩
  have target:FutureTimelike H.g H.timeDirection q (A V):=H.stationary_futureTimelike t p V v
  have g(u w:TVec p):H.g q (A u) (A w)=H.g p u w:=((H.metric_stationary t).2 p u w).symm
  refine ⟨H.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction q (A k) (A V) target ?_ ?_,g k k⟩
  · rw [g];exact ca.1
  · rw [g];exact ca.2
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_stationary_differential_preserves_the_true_future_null_cone_of_every_original_physical_generator_including_its_exact_null_quadratic_equality
