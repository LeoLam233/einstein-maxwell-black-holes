import TOD6_OTHER_END_ACTUAL_C30R_ONCE_A_TRUE_PHYSICAL_CAUSAL_TAIL_IS_VISIBLE_FROM_THE_ORIGINAL_END_IT_CANNOT_REACH_THE_ASSIGNED_OPPOSITE_CLOSED_HORIZON_EVEN_WITH_NO_HORIZON_MEMBERSHIP_CONDITION_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_ORIGINAL_SIGNED_MAXIMAL_NULL_GEODESIC_PAYS_CAUSAL_ORDER_FOR_A_PAST_OR_FUTURE_OUTGOING_LAUNCH_ON_ITS_SAME_PHYSICAL_PARAMETER_INTERVAL_R3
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

theorem ClassificationInput.no_actual_finite_positive_parameter_on_the_true_signed_maximal_null_geodesic_reaches_the_other_closed_horizon_once_the_initial_right_germ_sees_the_original_end
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(up:Bool)
    (energy:H.flightEnergy z=0)(direction:if up then H.flightDirection z<0 else 0<H.flightDirection z):
    let I:=H.originalCenteredAffineDomain z;let γ:=fun t:ℝ=>(H.originalCenteredAffinePhase z t).1
    (∀ᶠ r:ℝ in 𝓝[>] 0,γ r∈if up then chronoFuture H.g H.timeDirection H.saturatedEnd else chronoPast H.g H.timeDirection H.saturatedEnd)→
    ∀T∈I,0<T→γ T∉(if up then H.HminusClosed else H.HplusClosed):=by
  intro I γ visible T hT pos
  obtain ⟨openI,_,_,_,_⟩:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  obtain ⟨P,hP⟩:=hT
  have hT':T∈I:=⟨P,hP⟩
  have zI:(0:ℝ)∈I:=⟨P,P.zero⟩
  have contained:∀ᶠ r:ℝ in 𝓝[>] 0,r∈I:=nhdsWithin_le_nhds (openI.mem_nhds zI)
  have earlier:∀ᶠ r:ℝ in 𝓝[>] 0,r<T:=nhdsWithin_le_nhds (Iio_mem_nhds pos)
  obtain ⟨r,v,ri,rt⟩:=(visible.and (contained.and earlier)).exists
  have move:=H.both_physical_time_orientations_of_the_actual_signed_affine_null_ray_own_their_original_ambient_causal_order_between_two_attained_events z up energy direction r ri T hT' rt
  obtain ⟨plus,minus⟩:=H.an_actual_causal_tail_visible_from_the_original_end_cannot_meet_the_opposite_closed_horizon_in_its_respective_direction
  cases b:up
  · have vis:γ r∈chronoPast H.g H.timeDirection H.saturatedEnd:=by simpa only [b,Bool.false_eq_true,ite_false] using v
    have order:CausalReach H.g H.timeDirection (γ T) (γ r):=by simpa only [b,Bool.false_eq_true,ite_false] using move
    exact minus vis order
  · have vis:γ r∈chronoFuture H.g H.timeDirection H.saturatedEnd:=by simpa only [b,ite_true] using v
    have order:CausalReach H.g H.timeDirection (γ r) (γ T):=by simpa only [b,ite_true] using move
    exact plus vis order
end
end EMClassification
#print axioms EMClassification.ClassificationInput.no_actual_finite_positive_parameter_on_the_true_signed_maximal_null_geodesic_reaches_the_other_closed_horizon_once_the_initial_right_germ_sees_the_original_end
