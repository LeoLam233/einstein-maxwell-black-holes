import TOD6_OTHER_END_ACTUAL_C30R_THE_MAXIMAL_ACTUAL_GEODESIC_FROM_A_MATCHING_POSITIVELY_SCALED_ORIGINAL_PHASE_IS_THE_SAME_MAXIMAL_RAY_AT_EVERY_ONE_OF_ITS_ATTAINED_PARAMETERS_R2
import TOD6_OTHER_END_ACTUAL_C30R_AN_ATTAINED_POSITIVELY_SCALED_PHYSICAL_PHASE_CAN_TRACE_THE_SAME_ORIGINAL_GEODESIC_BACK_TO_ITS_OWN_TRUE_LAUNCH_ON_THE_RESTARTED_MAXIMAL_DOMAIN_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_AFFINE_GEODESIC_DOMAIN_FROM_EVERY_PHYSICAL_INITIAL_PHASE_CONTAINS_A_TRUE_POSITIVE_WIDTH_ABOUT_ZERO_BY_THE_ACTUAL_METRIC_IVP_R4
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

namespace ClassificationInput
def originalSameOrientedAffineGenerator (H:ClassificationInput (M:=M) (S:=S)) (z w:M×SpaceTimeModel):Prop:=
  ∃t∈H.originalCenteredAffineDomain z,∃d:ℝ,0<d ∧ H.originalCenteredAffinePhase z t=phaseScale d w
theorem original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
    (H:ClassificationInput (M:=M) (S:=S)):Equivalence H.originalSameOrientedAffineGenerator:=by
  constructor
  · intro z
    obtain ⟨δ,pos,room⟩:=H.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis z.1 z.2
    have inside:(0:ℝ)∈H.originalCenteredAffineDomain z:=room ⟨by linarith,pos⟩
    obtain ⟨P,p0⟩:=inside
    have meet:= (H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z).2.2.2.1 P p0
    refine ⟨0,⟨P,p0⟩,1,zero_lt_one,meet.trans ?_⟩
    rw [P.start];exact Prod.ext rfl (one_smul ℝ z.2).symm
  · intro z w h
    obtain ⟨t,ht,d,dp,eq⟩:=h
    obtain ⟨back,phase⟩:=H.an_attained_positively_scaled_native_phase_reaches_the_original_launch_with_its_exact_inverse_velocity_multiplier_and_signed_return_time z w t d dp ht eq
    exact ⟨-t*d,back,d⁻¹,inv_pos.mpr dp,phase⟩
  · intro z w v h h'
    obtain ⟨t,ht,d,dp,eq⟩:=h
    obtain ⟨u,hu,b,bp,eq'⟩:=h'
    obtain ⟨reach,phase⟩:=H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic z w t d dp ht eq u hu
    refine ⟨u/d+t,reach,d*b,mul_pos dp bp,phase.trans ?_⟩
    rw [eq'];exact Prod.ext rfl (smul_smul d b v.2)
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
