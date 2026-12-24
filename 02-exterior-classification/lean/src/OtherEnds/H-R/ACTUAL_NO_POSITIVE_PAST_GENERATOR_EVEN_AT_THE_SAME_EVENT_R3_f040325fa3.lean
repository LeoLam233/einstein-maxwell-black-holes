import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_ACTUAL_CLOSURE_OF_AN_ACAUSAL_SEPARATED_SMOOTH_SECTION_HAS_NO_CHRONOLOGICALLY_COMPARABLE_PROJECTED_EDGE_POINTS_EVEN_WHEN_TWO_ORIGINAL_LABELS_HAVE_THE_SAME_EVENT
import TOD6_OTHER_END_ACTUAL_A_TRUE_FUTURE_NULL_GENERATOR_AND_AN_INWARD_DIRECTION_OF_POSITIVE_PHYSICAL_PAIRING_GIVE_A_STRICT_FUTURE_TIMELIKE_SECANT_DIRECTION_ON_THE_ORIGINAL_SPACETIME_R2
import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_SPACETIME_CURVES_ISSUING_AT_ONE_POINT_WITH_STRICT_FUTURE_TIMELIKE_DIFFERENCE_OF_THEIR_PHYSICAL_VELOCITIES_HAVE_TIMELIKE_ORDERED_ENDPOINTS_FOR_ALL_SUFFICIENTLY_SHORT_POSITIVE_TIMES_R3
import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_REVERSE_OF_EVERY_NONTRIVIAL_SUBSEGMENT_OF_AN_ACTUAL_PAST_NULL_GENERATOR_IS_A_FUTURE_CAUSAL_PIECE_OF_THE_ORIGINAL_TIME_ORIENTATION_EVEN_IF_ITS_TWO_EVENTS_COINCIDE_R2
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

theorem ClassificationInput.no_positive_past_null_segment_with_a_true_inward_arc_of_the_same_finite_section_and_strict_physical_pairing_connects_two_projected_points_of_its_acausal_closure_even_when_the_events_coincide
    (H:ClassificationInput (M:=M) (S:=S)) (C:Set H.outside)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (γ u:ℝ→M) (same:u 0=γ 0) (W:TVec (γ 0))
    (ud:MDifferentiableAt RModel STModel u 0) (wj:HEq (velocity u 0) W)
    (gd:MDifferentiableAt RModel STModel γ 0) (gc:ContinuousOn γ (Icc (0:ℝ) 1))
    (causal:∀t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel γ t ∧ FutureCausal H.g H.timeDirection (γ t) (-(velocity γ t)))
    (null:H.g (γ 0) (velocity γ 0) (velocity γ 0)=0)
    (past:FutureCausal H.g H.timeDirection (γ 0) (-(velocity γ 0)))
    (inward:0<H.g (γ 0) (velocity γ 0) W)
    (actual:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(∃a∈Ioo (0:ℝ) 1,Chronological H.g H.timeDirection (γ a) (u t))→u t∈Subtype.val '' C):
    γ 1∉closure (Subtype.val '' C):=by
  intro last
  let k:=velocity γ 0
  have k0:H.g (γ 0) (-k) (-k)=0:=by simpa only [map_neg,neg_apply,neg_neg] using null
  have wk:0<H.g (γ 0) (-k) (-W):=by simpa only [map_neg,neg_apply,neg_neg] using inward
  obtain ⟨A,ap,s⟩:=H.the_true_future_null_generator_with_positive_pairing_against_the_actual_inward_section_direction_has_a_strict_future_timelike_difference_after_one_positive_rescaling (γ 0) (-k) (-W) k0 past.2 wk
  have eq:A • (-k)-(-W)=W-A • k:=by rw [smul_neg];abel
  have strict:FutureTimelike H.g H.timeDirection (γ 0) (W-A • k):=eq ▸ s
  let β:=positiveAffineCut 0 A
  have b0:β 0=0:=by simp [β,positiveAffineCut]
  have bd:MDifferentiableAt RModel RModel β 0:=mdifferentiableAt_iff_differentiableAt.mpr (positiveAffineCut_hasDerivAt 0 A 0).differentiableAt
  have dg:MDifferentiableAt RModel STModel γ (β 0):=b0.symm ▸ gd
  have w:HEq (velocity (γ ∘ β) 0) (A • k):=by
    apply HEq.trans (heq_of_eq (velocity_positiveAffineCut γ 0 A 0 dg))
    change HEq ((A-0) • velocity γ (β 0)) (A • velocity γ 0)
    rw [sub_zero]
    have samev(r s:ℝ)(e:r=s):HEq (A • velocity γ r) (A • velocity γ s):=by cases e;rfl
    exact samev _ _ b0
  have sec:=H.two_genuine_original_spacetime_curves_with_future_timelike_difference_of_initial_physical_velocities_have_a_real_timelike_piece_between_their_forward_endpoints_for_every_sufficiently_short_time (γ 0) (γ ∘ β) u (A • k) W (congrArg γ b0) same (dg.comp 0 bd) ud w wj strict
  have s1:∀ᶠ t in 𝓝[>] (0:ℝ),β t<1:=bd.continuousAt.continuousWithinAt (isOpen_Iio.mem_nhds (show β 0<1 by rw [b0];norm_num))
  have positive:∀ᶠ t in 𝓝[>] (0:ℝ),0<β t:=by
    filter_upwards [self_mem_nhdsWithin] with t h
    simpa only [β,positiveAffineCut,sub_zero,zero_add] using mul_pos ap (show 0<t from h)
  obtain ⟨t,toward,inside,lower,upper⟩:=(sec.and (actual.and (positive.and s1))).exists
  have tail:=the_same_genuine_past_null_curve_on_a_closed_parameter_interval_gives_an_actual_future_causal_piece_from_any_later_parameter_to_an_earlier_one_including_equal_physical_events H.g H.timeDirection γ (a:=β t) (b:=1) lower.le upper le_rfl gc causal
  have push:=actual_ambient_piece_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction tail
  have x:=inside ⟨β t,⟨lower,upper⟩,Relation.TransGen.single toward⟩
  have ach:= (H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events C ac).1
  exact ach (γ 1) last (u t) (subset_closure x) (push.2 (u t) (Relation.TransGen.single toward))
end
end EMClassification
#print axioms EMClassification.ClassificationInput.no_positive_past_null_segment_with_a_true_inward_arc_of_the_same_finite_section_and_strict_physical_pairing_connects_two_projected_points_of_its_acausal_closure_even_when_the_events_coincide
