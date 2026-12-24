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
theorem ClassificationInput.the_true_oriented_maximal_affine_generator_has_only_one_original_origin_and_positive_ray_once_each_candidate_outward_launch_cannot_reach_another_closed_origin
    (H:ClassificationInput (M:=M) (S:=S))(O:Set M)(z w:M×SpaceTimeModel)(zo:z.1∈O)(wo:w.1∈O)
    (zn:∀t∈H.originalCenteredAffineDomain z,0<t→(H.originalCenteredAffinePhase z t).1∉O)
    (wn:∀t∈H.originalCenteredAffineDomain w,0<t→(H.originalCenteredAffinePhase w t).1∉O):
    H.originalSameOrientedAffineGenerator z w→z.1=w.1 ∧ ∃h:ℝ,0<h ∧ z=phaseScale h w ∧
      ∀t∈H.originalCenteredAffineDomain z,∀d:ℝ,0<d→H.originalCenteredAffinePhase z t=phaseScale d w→t=0:=by
  have zero(t d:ℝ)(ht:t∈H.originalCenteredAffineDomain z)(dp:0<d)(hit:H.originalCenteredAffinePhase z t=phaseScale d w):t=0:=by
    have zhit:(H.originalCenteredAffinePhase z t).1=w.1:=by
      have k:=congrArg (fun e:M×SpaceTimeModel=>e.1) hit
      exact k
    rcases lt_trichotomy t 0 with neg|eq|pos
    · obtain ⟨dom,back⟩:=H.an_attained_positively_scaled_native_phase_reaches_the_original_launch_with_its_exact_inverse_velocity_multiplier_and_signed_return_time z w t d dp ht hit
      have wh:(H.originalCenteredAffinePhase w (-t*d)).1=z.1:=by
        have k:=congrArg (fun e:M×SpaceTimeModel=>e.1) back
        exact k
      exact (wn _ dom (mul_pos (neg_pos.mpr neg) dp) (wh.symm ▸ zo)).elim
    · exact eq
    · exact (zn t ht pos (zhit.symm ▸ wo)).elim
  rintro ⟨t,ht,d,dp,hit⟩
  have tz:=zero t d ht dp hit
  have init:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  rw [tz,init.2.2.1] at hit
  have proj:=congrArg (fun e:M×SpaceTimeModel=>e.1) hit
  exact ⟨proj,d,dp,hit,fun t ht d dp hit=>zero t d ht dp hit⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_oriented_maximal_affine_generator_has_only_one_original_origin_and_positive_ray_once_each_candidate_outward_launch_cannot_reach_another_closed_origin
