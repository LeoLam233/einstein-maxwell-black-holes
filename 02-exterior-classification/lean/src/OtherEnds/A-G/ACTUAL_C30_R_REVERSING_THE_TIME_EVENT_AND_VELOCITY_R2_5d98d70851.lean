import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_NULL_PHASE_OWNS_ONE_MAXIMAL_OPEN_INTERVAL_AND_ONE_ACTUAL_AFFINE_GEODESIC_GLUE_WITHOUT_ASSUMING_GEODESIC_COMPLETENESS_R3
import TOD6_ACTUAL_TIME_REVERSE_CLASSIFICATION_INPUT_R7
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

theorem ClassificationInput.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch
    (H:ClassificationInput (M:=M) (S:=S)) (z:M×SpaceTimeModel):
    H.horizonTimeReverse.originalCenteredAffineDomain z=H.originalCenteredAffineDomain z ∧
    Set.EqOn (H.horizonTimeReverse.originalCenteredAffinePhase z) (H.originalCenteredAffinePhase z) (H.originalCenteredAffineDomain z):=by
  let B:=H.horizonTimeReverse
  let forward(P:H.OriginalAffineCenteredNativePatch z):B.OriginalAffineCenteredNativePatch z:=
    ⟨P.lo,P.hi,P.zero,P.path,P.start,fun t ht=>⟨(P.geo t ht).cont,(P.geo t ht).read⟩⟩
  let backward(P:B.OriginalAffineCenteredNativePatch z):H.OriginalAffineCenteredNativePatch z:=
    ⟨P.lo,P.hi,P.zero,P.path,P.start,fun t ht=>⟨(P.geo t ht).cont,(P.geo t ht).read⟩⟩
  have un:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  have re:=B.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  refine ⟨Set.ext (fun t=>⟨?_,?_⟩),?_⟩
  · rintro ⟨P,ht⟩;exact ⟨backward P,ht⟩
  · rintro ⟨P,ht⟩;exact ⟨forward P,ht⟩
  · rintro t ⟨P,ht⟩
    exact (re.2.2.2.1 (forward P) ht).trans ((un.2.2.2.1 P ht).symm)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch
