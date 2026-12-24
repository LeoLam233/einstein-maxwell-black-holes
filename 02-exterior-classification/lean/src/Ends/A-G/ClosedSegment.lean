import C30RSeatEndsAffineUniqueness
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_ORIGINAL_SIGNED_MAXIMAL_NULL_GEODESIC_PAYS_CAUSAL_ORDER_FOR_A_PAST_OR_FUTURE_OUTGOING_LAUNCH_ON_ITS_SAME_PHYSICAL_PARAMETER_INTERVAL_R3
open Set Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Both signed rays give a genuine original closed unit segment to any
positive attained time. Time reversal does not reverse the affine parameter. -/
theorem actual_closed_null_segment_from_either_outgoing_mark
    (H:ClassificationInput (M:=M) (S:=S)) (z:M×SpaceTimeModel)(b:Bool)
    (en:H.flightEnergy z=0)(ori:if b then H.flightDirection z<0 else 0<H.flightDirection z)
    (t:ℝ)(ht:t∈H.originalCenteredAffineDomain z)(tp:0<t) :
    ∃γ:ℝ→M,γ 0=z.1 ∧ γ 1=(H.originalCenteredAffinePhase z t).1 ∧ ContinuousOn γ (Icc (0:ℝ) 1) ∧
      velocity γ 0=t • z.2 ∧ ∀u∈Icc (0:ℝ) 1, MDifferentiableAt RModel STModel γ u ∧
        (if b then FutureCausal H.g H.timeDirection (γ u) (velocity γ u) else FutureCausal H.g H.timeDirection (γ u) (-(velocity γ u))) := by
  let J:=if b then H else H.horizonTimeReverse
  have energy:J.flightEnergy z=0:=by cases b <;> exact en
  have dir:J.flightDirection z<0:=by
    cases b
    · change H.g z.1 z.2 (-H.timeDirection z.1)<0
      rw [map_neg,neg_lt_zero];exact ori
    · exact ori
  have eqD:J.originalCenteredAffineDomain z=H.originalCenteredAffineDomain z ∧
      EqOn (J.originalCenteredAffinePhase z) (H.originalCenteredAffinePhase z) (H.originalCenteredAffineDomain z):=by
    cases b
    · exact H.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch z
    · exact ⟨rfl,fun _ _=>rfl⟩
  let γ:=fun u:ℝ=>(J.originalCenteredAffinePhase z ((t-0)*u+0)).1
  obtain ⟨h0,p0⟩:=true_zero_read J z
  have inJ:t∈J.originalCenteredAffineDomain z:=eqD.1.symm ▸ ht
  obtain ⟨en',dir'⟩:=J.the_original_future_null_initial_velocity_stays_null_and_physically_future_at_every_signed_parameter_of_its_maximal_affine_geodesic z energy dir t inJ
  obtain ⟨start,stop,cont,v0,_,seg⟩:=J.every_finite_closed_piece_of_the_original_maximal_affine_ray_between_two_attained_parameters_is_a_true_physical_future_null_unit_segment_with_its_own_two_endpoint_velocities z 0 t tp h0 inJ en' dir'
  refine ⟨γ,start.trans (congrArg Prod.fst p0),stop.trans (congrArg Prod.fst (eqD.2 ht)),cont,?_,?_⟩
  · simpa only [sub_zero,p0] using v0
  · intro u inU
    have d:=seg u inU
    refine ⟨d.1,?_⟩
    have ca:FutureCausal J.g J.timeDirection (γ u) (velocity γ u):=d.2.2
    cases b
    · change FutureCausal H.g H.timeDirection (γ u) (-(velocity γ u))
      obtain ⟨q,s⟩:=ca
      change H.g (γ u) (velocity γ u) (velocity γ u)≤0 at q
      change H.g (γ u) (velocity γ u) (-H.timeDirection (γ u))<0 at s
      constructor
      · simpa only [map_neg,neg_apply,neg_neg] using q
      · simpa only [map_neg,neg_apply] using s
    · exact ca
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_closed_null_segment_from_either_outgoing_mark
