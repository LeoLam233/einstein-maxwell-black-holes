import TOD6_OTHER_END_ACTUAL_C30R_TWO_ATTAINED_PARAMETERS_OF_THE_TRUE_MAXIMAL_ORIGINAL_NULL_RAY_PAY_THE_ACTUAL_FUTURE_CAUSAL_CLOSED_UNIT_SEGMENT_AND_BOTH_ENDPOINT_VELOCITIES_WITHOUT_ANY_GLOBAL_HORIZON_INVARIANCE_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_FUTURE_NULL_INITIAL_VELOCITY_RETAINS_ITS_ENERGY_AND_STRICT_PHYSICAL_ORIENTATION_ON_THE_ENTIRE_ACTUALLY_ATTAINED_SIGNED_MAXIMAL_AFFINE_INTERVAL_R3
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_STATIONARY_SWEEP_OF_A_COMPACT_FUTURE_HORIZON_EDGE_HAS_A_UNIFORM_CHRONOLOGICAL_TIME_GAP_AFTER_WHICH_NO_TRUE_CAUSAL_CURVE_CAN_RUN_FROM_ANY_LATER_MARKED_POINT_BACK_TO_ANY_EARLIER_MARKED_POINT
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

theorem ClassificationInput.one_compact_original_ordinary_finite_edge_pays_the_same_uniform_strict_order_gap_for_every_reading_on_every_genuine_future_affine_generator_without_assuming_an_order_bound
    (H:ClassificationInput (M:=M) (S:=S)) (C:Set H.outside)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (o:H.outside)(ho:o∈C)(K:Set M)(ck:IsCompact K)(one:K⊆H.Hplus)(edge:K⊆closure (Subtype.val '' C:Set M)):
    ∃A>0,∀a b:ℝ,A≤b-a→∀x∈K,∀y∈K,∀z:M×SpaceTimeModel,
      H.flightEnergy z=0→H.flightDirection z<0→
      ∀u∈H.originalCenteredAffineDomain z,∀v∈H.originalCenteredAffineDomain z,
        (H.originalCenteredAffinePhase z u).1=H.flow.eval a x→
        (H.originalCenteredAffinePhase z v).1=H.flow.eval b y→u<v:=by
  obtain ⟨A,ap,order⟩:=H.the_two_actual_stationary_sweeps_of_any_compact_one_sheet_finite_edge_have_a_uniform_real_time_gap_beyond_which_no_forward_generator_can_run_from_the_later_event_back_to_the_earlier_one C ac o ho K ck one edge
  refine ⟨A,ap,?_⟩
  intro a b diff x hx y hy z en ft u hu v hv eqA eqB
  by_contra wrong
  have fail:=order a b diff x hx y hy
  apply fail
  rw [←eqB,←eqA]
  rcases lt_or_eq_of_le (le_of_not_gt wrong) with sm|same
  · obtain ⟨endE,endF⟩:=H.the_original_future_null_initial_velocity_stays_null_and_physically_future_at_every_signed_parameter_of_its_maximal_affine_geodesic z en ft u hu
    obtain ⟨z0,z1,ct,_,_,seg⟩:=H.every_finite_closed_piece_of_the_original_maximal_affine_ray_between_two_attained_parameters_is_a_true_physical_future_null_unit_segment_with_its_own_two_endpoint_velocities z v u sm hv hu endE endF
    apply Relation.ReflTransGen.single
    refine ⟨_,z0,z1,ct,fun t ht=>?_⟩
    have q:=seg t (Ioo_subset_Icc_self ht)
    exact ⟨q.1,q.2.2⟩
  · rw [same];exact Relation.ReflTransGen.refl
end
end EMClassification
#print axioms EMClassification.ClassificationInput.one_compact_original_ordinary_finite_edge_pays_the_same_uniform_strict_order_gap_for_every_reading_on_every_genuine_future_affine_generator_without_assuming_an_order_bound
