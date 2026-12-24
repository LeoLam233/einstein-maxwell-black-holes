import TOD6_OTHER_END_ACTUAL_RAW_C30R_STATIONARITY_TRANSLATES_EVERY_COMPACT_FUTURE_HORIZON_EDGE_STRICTLY_INTO_THE_CHRONOLOGICAL_FUTURE_OF_ANY_ORIGINAL_DOC_POINT_AND_EVERY_COMPACT_PAST_EDGE_BACKWARDS_WITH_ONE_REAL_TIME_R2
import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_ACTUAL_CLOSURE_OF_AN_ACAUSAL_SEPARATED_SMOOTH_SECTION_HAS_NO_CHRONOLOGICALLY_COMPARABLE_PROJECTED_EDGE_POINTS_EVEN_WHEN_TWO_ORIGINAL_LABELS_HAVE_THE_SAME_EVENT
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

theorem ClassificationInput.the_two_actual_stationary_sweeps_of_any_compact_one_sheet_finite_edge_have_a_uniform_real_time_gap_beyond_which_no_forward_generator_can_run_from_the_later_event_back_to_the_earlier_one
    (H:ClassificationInput (M:=M) (S:=S)) (C:Set H.outside)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (p:H.outside) (hp:p∈C) (K:Set M) (cK:IsCompact K) (hK:K⊆H.Hplus)
    (edge:K⊆closure (Subtype.val '' C:Set M)):
    ∃A>0,∀a b:ℝ,A≤b-a→∀x∈K,∀y∈K,¬ CausalReach H.g H.timeDirection (H.flow.eval b y) (H.flow.eval a x):=by
  obtain ⟨A,pA,ev⟩:=H.the_original_stationary_flow_eventually_translates_an_entire_compact_genuine_future_horizon_set_into_the_chronological_future_of_the_same_exterior_point_and_the_past_set_into_its_past p.val p.property K ∅ cK isCompact_empty hK (empty_subset _)
  have ach:= (H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events C ac).1
  refine ⟨A,pA,?_⟩
  intro a b dt x hx y hy rev
  have order:=H.stationary_chronological a ((ev (b-a) dt).1 y hy)
  rw [←H.flow.add,show a+(b-a)=b by ring] at order
  have push:=actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction rev
  have f:=push.1 (H.flow.eval a p) order
  have back:=H.stationary_chronological (-a) f
  rw [←H.flow.add,←H.flow.add,neg_add_cancel,H.flow.zero,H.flow.zero] at back
  exact ach p (subset_closure ⟨p,hp,rfl⟩) x (edge hx) back
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_two_actual_stationary_sweeps_of_any_compact_one_sheet_finite_edge_have_a_uniform_real_time_gap_beyond_which_no_forward_generator_can_run_from_the_later_event_back_to_the_earlier_one
