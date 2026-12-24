import TOD6_OTHER_END_ACTUAL_C30R_TAKING_THE_ACTUAL_SPACETIME_CLOSURE_OF_THE_NEW_ACAUSAL_DOC_CUT_EXCLUDES_STRICT_CHRONOLOGY_BETWEEN_EVERY_ORIGINAL_INTERIOR_CUT_POINT_AND_EVERY_FINITE_EDGE_POINT_IN_BOTH_DIRECTIONS
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ACTUAL_EVENT_VISIBLE_FROM_THE_ORIGINAL_END_OVERTAKES_ANY_FIXED_TRUE_DOC_EVENT_UNDER_ALL_SUFFICIENTLY_LATE_STATIONARY_TRANSLATES_IN_THE_CORRECT_TIME_DIRECTION_R3
import TOD6_OTHER_END_ACTUAL_C30R_AT_A_TRUE_FIXED_PHYSICAL_BIFURCATION_ORIGIN_A_STATIONARY_RETURN_WITH_CONTRACTING_POSITIVE_NULL_MULTIPLIER_SENDS_EVERY_ITERATE_OF_AN_ATTAINED_OUTWARD_EVENT_TO_THE_ORIGINAL_CLOSED_AFFINE_SEGMENT_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_ORIGINAL_SIGNED_MAXIMAL_NULL_GEODESIC_PAYS_CAUSAL_ORDER_FOR_A_PAST_OR_FUTURE_OUTGOING_LAUNCH_ON_ITS_SAME_PHYSICAL_PARAMETER_INTERVAL_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_AMBIENT_PUSHUP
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
theorem ClassificationInput.a_true_positive_period_at_an_actual_bifurcation_origin_has_strict_expansion_on_every_component_meeting_a_genuine_ordinary_cut_point_from_either_horizon_with_no_assumed_drift
    (H:ClassificationInput (M:=M) (S:=S))(C:Set H.outside)(p:H.outside)(pc:p∈C)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (z:M×SpaceTimeModel)(b:Bool)(P a t:ℝ)(hp:0<P)(ap:0<a)(ht:t∈H.originalCenteredAffineDomain z)(tp:0≤t)
    (en:H.flightEnergy z=0)(fwd:if b then H.flightDirection z<0 else 0<H.flightDirection z)
    (ret:H.stationaryPhase (if b then P else -P) z=phaseScale a z):
    let γ:=fun r:ℝ=>(H.originalCenteredAffinePhase z r).1
    γ t∈closure (Subtype.val '' C)→γ t∈(if b then H.Hplus else H.Hminus)→1<a:=by
  intro γ limit ord
  by_contra notExp
  have bound:a≤1:=le_of_not_gt notExp
  let s:=if b then P else -P
  have pow:=H.a_stationary_return_at_a_true_origin_with_multiplier_at_most_one_keeps_every_positive_iterate_on_the_original_closed_affine_segment_with_its_exact_new_time z s a t ap bound ret ht tp
  have vis:γ t∈(if b then chronoFuture H.g H.timeDirection H.saturatedEnd else chronoPast H.g H.timeDirection H.saturatedEnd):=by
    cases h:b
    · exact (show γ t∈H.Hminus by simpa only [h,Bool.false_eq_true,ite_false] using ord).2
    · exact (show γ t∈H.Hplus by simpa only [h,ite_true] using ord).2
  obtain ⟨A,late⟩:=H.the_original_remote_timelike_line_forces_all_late_stationary_translates_of_any_visible_physical_event_to_be_strictly_beyond_any_fixed_original_DOC_event_in_the_correct_direction p (γ t) b vis
  obtain ⟨n,hn⟩:=exists_nat_gt (A/P)
  have np:A<(n:ℝ)*P:=(div_lt_iff₀ hp).mp hn
  have step:=late ((n:ℝ)*P) np
  obtain ⟨dom,band,retn⟩:=pow n
  have no:=H.the_real_acausal_DOC_cut_itself_rules_out_either_strict_chronology_between_one_of_its_actual_interior_events_and_an_ambient_limit_point_of_the_very_same_section C ac p pc (γ t) limit
  have order:if b then CausalReach H.g H.timeDirection (γ (a^n*t)) (γ t) else CausalReach H.g H.timeDirection (γ t) (γ (a^n*t)):=by
    rcases band.2.lt_or_eq with less|eq
    · exact H.both_physical_time_orientations_of_the_actual_signed_affine_null_ray_own_their_original_ambient_causal_order_between_two_attained_events z b en fwd _ dom _ ht less
    · rw [eq];split <;> exact Relation.ReflTransGen.refl
  cases h:b
  · have eq: H.flow.eval (-(n*P)) (γ t)=γ (a^n*t):=by simpa only [s,h,Bool.false_eq_true,ite_false,mul_neg] using retn
    have ch:Chronological H.g H.timeDirection (H.flow.eval (-(n*P)) (γ t)) p.val:=by simpa only [h,Bool.false_eq_true,ite_false] using step
    rw [eq] at ch
    have reach:CausalReach H.g H.timeDirection (γ t) (γ (a^n*t)):=by simpa only [h,Bool.false_eq_true,ite_false] using order
    exact no.2 ((actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction reach).2 p.val ch)
  · have eq:H.flow.eval (n*P) (γ t)=γ (a^n*t):=by simpa only [s,h,ite_true] using retn
    have ch:Chronological H.g H.timeDirection p.val (H.flow.eval (n*P) (γ t)):=by simpa only [h,ite_true] using step
    rw [eq] at ch
    have reach:CausalReach H.g H.timeDirection (γ (a^n*t)) (γ t):=by simpa only [h,ite_true] using order
    exact no.1 ((actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction reach).1 p.val ch)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_true_positive_period_at_an_actual_bifurcation_origin_has_strict_expansion_on_every_component_meeting_a_genuine_ordinary_cut_point_from_either_horizon_with_no_assumed_drift
