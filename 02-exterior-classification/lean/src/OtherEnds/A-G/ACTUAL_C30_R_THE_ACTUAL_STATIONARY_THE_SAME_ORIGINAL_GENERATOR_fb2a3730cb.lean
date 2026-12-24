import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_STATIONARY_ISOMETRY_COMMUTES_WITH_THE_WHOLE_TRUE_MAXIMAL_SIGNED_AFFINE_GEODESIC_AND_PRESERVES_ITS_OWN_DOMAIN_AND_PHYSICAL_VELOCITY_EXACTLY
import TOD6_OTHER_END_ACTUAL_C30R_POSITIVELY_ORIENTED_REACHABILITY_ON_THE_ACTUAL_MAXIMAL_PHYSICAL_GEODESIC_IS_AN_EQUIVALENCE_RELATION_ON_ORIGINAL_SPACETIME_PHASES_R2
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

open ClassificationInput in
theorem ClassificationInput.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator
    (H:ClassificationInput (M:=M) (S:=S)):
    (∀z w:M×SpaceTimeModel,∀d:ℝ,0<d→z=phaseScale d w→H.originalSameOrientedAffineGenerator z w) ∧
    ∀z w:M×SpaceTimeModel,∀s:ℝ,H.originalSameOrientedAffineGenerator z w→H.originalSameOrientedAffineGenerator (H.stationaryPhase s z) (H.stationaryPhase s w):=by
  constructor
  · intro z w d dp eq
    obtain ⟨r,rp,band⟩:=H.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis z.1 z.2
    have init:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
    exact ⟨0,band ⟨neg_lt_zero.mpr rp,rp⟩,d,dp,init.2.2.1.trans eq⟩
  · rintro z w s ⟨t,ht,d,dp,eq⟩
    obtain ⟨I,flow⟩:=H.the_actual_stationary_isometry_commutes_at_every_attained_signed_affine_parameter_with_the_original_maximal_geodesic_and_preserves_its_entire_native_parameter_domain s z
    refine ⟨t,I.symm ▸ ht,d,dp,(flow t ht).trans ((congrArg (H.stationaryPhase s) eq).trans ?_)⟩
    apply Prod.ext
    · rfl
    · let J:SpaceTimeModel→L[ℝ]SpaceTimeModel:=H.framePush s w.1
      exact J.map_smul d w.2
end
end EMClassification
#print axioms EMClassification.ClassificationInput.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator
