import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_FINITE_PHYSICAL_GEODESIC_SEGMENT_CAN_BE_RECENTERED_AND_POSITIVELY_RESCALED_WITH_THE_EXACT_TRANSFORMED_DOMAIN_EVENT_AND_VELOCITY_R2
import TOD6_OTHER_END_ACTUAL_C30R_A_FINITE_CHAIN_ADVANCES_THE_MAXIMAL_ACTUAL_AFFINE_GENERATOR_ACROSS_A_TRUE_NEW_PHYSICAL_CHART_AT_ANY_MATCHING_PHASE_NOT_JUST_AT_A_MONOTONE_CLOCK_R5
import RAY_ACTUAL_SHORTER_RELATIONS_R3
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

open ClassificationInput
theorem ClassificationInput.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic
    (H:ClassificationInput (M:=M) (S:=S)) (z w:M×SpaceTimeModel) (t d:ℝ)
    (dt:0<d) (ht:t∈H.originalCenteredAffineDomain z)
    (hit:H.originalCenteredAffinePhase z t=phaseScale d w):
    ∀u∈H.originalCenteredAffineDomain w, u/d+t∈H.originalCenteredAffineDomain z ∧
       H.originalCenteredAffinePhase z (u/d+t)=phaseScale d (H.originalCenteredAffinePhase w u):=by
  obtain ⟨P,pt⟩:=ht
  have original:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  have other:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity w
  intro u hu
  obtain ⟨Q,qu⟩:=hu
  let A:=Q.lo/d+t
  let B:=Q.hi/d+t
  let c:=fun r:ℝ=>phaseScale d (Q.path (d*(r-t)+0))
  obtain ⟨ord,ct,vals,ge⟩:=H.the_actual_physical_geodesic_on_a_signed_open_interval_pays_its_own_positive_affine_time_change_through_any_preassigned_original_event Q.path Q.lo Q.hi 0 t d dt Q.geo
  have toBand(v:ℝ)(vQ:v∈Ioo Q.lo Q.hi):v/d+t∈Ioo A B:=by simpa only [sub_zero] using (ord v).mp vQ
  have tc:t∈Ioo A B:=by simpa only [zero_div,zero_add] using toBand 0 Q.zero
  have join:P.path t=c t:=by
    calc P.path t = H.originalCenteredAffinePhase z t := (original.2.2.2.1 P pt).symm
         _ = phaseScale d w := hit
         _ = c t := by simpa only [Q.start] using ct.symm
  have newGeo:∀v∈Ioo A B,H.GeoAt c v:=by simpa only [sub_zero] using ge
  obtain ⟨R,rl,rh,_,qR,dom⟩:=H.the_true_original_affine_generator_extends_from_its_initial_phase_through_any_overlapping_native_geodesic_chart_whose_physical_phase_matches_once_even_when_the_counterlabelled_time_reverses z P A B c newGeo t pt tc join
  have us:=toBand u qu
  have rr:u/d+t∈Ioo R.lo R.hi:=by
    rw [rl,rh]
    exact ⟨(min_le_right _ _).trans_lt us.1,us.2.trans_le (le_max_right _ _)⟩
  refine ⟨dom us,?_⟩
  calc H.originalCenteredAffinePhase z (u/d+t) = R.path (u/d+t) := original.2.2.2.1 R rr
       _ = c (u/d+t) := qR us
       _ = phaseScale d (Q.path u) := by simpa only [sub_zero] using vals u
       _ = phaseScale d (H.originalCenteredAffinePhase w u) := congrArg _ (other.2.2.2.1 Q qu).symm
end
end EMClassification
#print axioms EMClassification.ClassificationInput.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic
