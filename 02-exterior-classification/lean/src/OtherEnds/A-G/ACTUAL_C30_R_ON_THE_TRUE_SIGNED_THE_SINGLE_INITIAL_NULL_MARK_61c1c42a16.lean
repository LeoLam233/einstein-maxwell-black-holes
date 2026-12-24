import TOD6_OTHER_END_ACTUAL_C30R_TWO_ATTAINED_PARAMETERS_OF_THE_TRUE_MAXIMAL_ORIGINAL_NULL_RAY_PAY_THE_ACTUAL_FUTURE_CAUSAL_CLOSED_UNIT_SEGMENT_AND_BOTH_ENDPOINT_VELOCITIES_WITHOUT_ANY_GLOBAL_HORIZON_INVARIANCE_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_FUTURE_NULL_INITIAL_VELOCITY_RETAINS_ITS_ENERGY_AND_STRICT_PHYSICAL_ORIENTATION_ON_THE_ENTIRE_ACTUALLY_ATTAINED_SIGNED_MAXIMAL_AFFINE_INTERVAL_R3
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

theorem ClassificationInput.every_two_ordered_attained_events_on_the_actual_future_null_ray_outer_or_inner_have_ambient_causal_reach_from_no_assumptions_except_its_true_initial_mark
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(energy:H.flightEnergy z=0)(fwd:H.flightDirection z<0):
    ∀u∈H.originalCenteredAffineDomain z,∀v∈H.originalCenteredAffineDomain z,u<v→
      CausalReach H.g H.timeDirection (H.originalCenteredAffinePhase z u).1 (H.originalCenteredAffinePhase z v).1:=by
  intro u hu v hv uv
  let R:=H.originalCenteredAffinePhase z
  let c:=fun t:ℝ=>(R ((v-u)*t+u)).1
  obtain ⟨en,f⟩:=H.the_original_future_null_initial_velocity_stays_null_and_physically_future_at_every_signed_parameter_of_its_maximal_affine_geodesic z energy fwd v hv
  obtain ⟨z0,z1,cont,_,_,seg⟩:=H.every_finite_closed_piece_of_the_original_maximal_affine_ray_between_two_attained_parameters_is_a_true_physical_future_null_unit_segment_with_its_own_two_endpoint_velocities z u v uv hu hv en f
  apply Relation.ReflTransGen.single
  refine ⟨c,z0,z1,cont,?_⟩
  intro t ht
  have pt:=seg t (Ioo_subset_Icc_self ht)
  exact ⟨pt.1,pt.2.2⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_two_ordered_attained_events_on_the_actual_future_null_ray_outer_or_inner_have_ambient_causal_reach_from_no_assumptions_except_its_true_initial_mark
