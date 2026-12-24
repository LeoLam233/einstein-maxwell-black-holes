import TOD6_OTHER_END_ACTUAL_C30R_ON_THE_TRUE_SIGNED_MAXIMAL_NULL_GEODESIC_ANY_ORDERED_PAIR_OF_ACTUALLY_ATTAINED_EVENTS_HAS_THE_ORIGINAL_AMBIENT_CAUSAL_REACH_FROM_THE_SINGLE_INITIAL_NULL_MARK
import TOD6_OTHER_END_ACTUAL_C30R_REVERSING_THE_TIME_ORIENTATION_AND_THE_KILLING_FIELD_OF_THE_ORIGINAL_SPACETIME_PRESERVES_THE_EXACT_MAXIMAL_AFFINE_PARAMETER_DOMAIN_AND_EVERY_PHYSICAL_EVENT_AND_VELOCITY_R2
import TOD6_ACTUAL_TIME_REVERSE_CAUSAL_FOUNDATION_R2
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

theorem ClassificationInput.both_physical_time_orientations_of_the_actual_signed_affine_null_ray_own_their_original_ambient_causal_order_between_two_attained_events
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(up:Bool)
    (energy:H.flightEnergy z=0)(direction:if up then H.flightDirection z<0 else 0<H.flightDirection z):
    let γ:=fun t:ℝ=>(H.originalCenteredAffinePhase z t).1
    ∀r∈H.originalCenteredAffineDomain z,∀s∈H.originalCenteredAffineDomain z,r<s→
      (if up then CausalReach H.g H.timeDirection (γ r) (γ s) else CausalReach H.g H.timeDirection (γ s) (γ r)):=by
  intro γ r hr s hs lt
  cases b:up
  · simp only [Bool.false_eq_true,ite_false]
    let B:=H.horizonTimeReverse
    have f:H.flightDirection z>0:=by simpa only [b,Bool.false_eq_true,ite_false] using direction
    have df:B.flightDirection z<0:=by
      change H.g z.1 z.2 (-H.timeDirection z.1)<0
      rw [map_neg,neg_lt_zero];exact f
    obtain ⟨dom,path⟩:=H.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch z
    have go:=B.every_two_ordered_attained_events_on_the_actual_future_null_ray_outer_or_inner_have_ambient_causal_reach_from_no_assumptions_except_its_true_initial_mark z energy df r (dom.symm ▸ hr) s (dom.symm ▸ hs) lt
    have a:B.originalCenteredAffinePhase z r=H.originalCenteredAffinePhase z r:=path hr
    have d:B.originalCenteredAffinePhase z s=H.originalCenteredAffinePhase z s:=path hs
    rw [a,d] at go
    have rev:=horizon_actual_causalReach_reverse B.g B.timeDirection go
    change CausalReach H.g (fun x=> -(-H.timeDirection x)) (γ s) (γ r) at rev
    simpa only [neg_neg] using rev
  · simp only [ite_true]
    apply H.every_two_ordered_attained_events_on_the_actual_future_null_ray_outer_or_inner_have_ambient_causal_reach_from_no_assumptions_except_its_true_initial_mark z energy _ r hr s hs lt
    simpa only [b,ite_true] using direction
end
end EMClassification
#print axioms EMClassification.ClassificationInput.both_physical_time_orientations_of_the_actual_signed_affine_null_ray_own_their_original_ambient_causal_order_between_two_attained_events
