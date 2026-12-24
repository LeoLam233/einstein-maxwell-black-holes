import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_ACTUAL_CLOSURE_OF_AN_ACAUSAL_SEPARATED_SMOOTH_SECTION_HAS_NO_CHRONOLOGICALLY_COMPARABLE_PROJECTED_EDGE_POINTS_EVEN_WHEN_TWO_ORIGINAL_LABELS_HAVE_THE_SAME_EVENT
import TOD6_OTHER_END_ACTUAL_A_TRUE_FUTURE_NULL_GENERATOR_AND_AN_INWARD_DIRECTION_OF_POSITIVE_PHYSICAL_PAIRING_GIVE_A_STRICT_FUTURE_TIMELIKE_SECANT_DIRECTION_ON_THE_ORIGINAL_SPACETIME_R2
import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_SPACETIME_CURVES_ISSUING_AT_ONE_POINT_WITH_STRICT_FUTURE_TIMELIKE_DIFFERENCE_OF_THEIR_PHYSICAL_VELOCITIES_HAVE_TIMELIKE_ORDERED_ENDPOINTS_FOR_ALL_SUFFICIENTLY_SHORT_POSITIVE_TIMES_R3
import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_FORWARD_NULL_ARC_RESTRICTS_TO_A_REAL_AMBIENT_CAUSAL_PIECE_BETWEEN_ANY_TWO_DISTINCT_MARKED_PARAMETERS_INCLUDING_COINCIDENT_PHYSICAL_ENDPOINTS_R2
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

theorem ClassificationInput.at_a_true_future_finite_horizon_edge_the_first_variation_excludes_a_return_using_only_the_initial_horizon_germ_and_the_original_ambient_causal_tail
    (H:ClassificationInput (M:=M) (S:=S)) (C:Set H.outside)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (γ u:ℝ→M) (same:u 0=γ 0) (W:TVec (γ 0))
    (ud:MDifferentiableAt RModel STModel u 0) (wj:HEq (velocity u 0) W) (gd:MDifferentiableAt RModel STModel γ 0)
    (gc:ContinuousOn γ (Icc (0:ℝ) 1)) (causal:∀t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel γ t ∧ FutureCausal H.g H.timeDirection (γ t) (velocity γ t))
    (null:H.g (γ 0) (velocity γ 0) (velocity γ 0)=0)
    (pastPair:H.g (γ 0) (velocity γ 0) (H.timeDirection (γ 0))<0)
    (inward:0<H.g (γ 0) (velocity γ 0) W)
    (J:Set ℝ)(j0:J∈𝓝 0)
    (actual:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(∃a∈Ioo (0:ℝ) 1,a∈J ∧ Chronological H.g H.timeDirection (u t) (γ a))→u t∈Subtype.val '' C):
    γ 1∉closure (Subtype.val '' C):=by
  intro last
  have ach:∀x∈closure (Subtype.val '' C),∀y∈closure (Subtype.val '' C),¬Chronological H.g H.timeDirection x y:=
    (H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events C ac).1
  obtain ⟨A,ap,strict⟩:=H.the_true_future_null_generator_with_positive_pairing_against_the_actual_inward_section_direction_has_a_strict_future_timelike_difference_after_one_positive_rescaling (γ 0) _ W null pastPair inward
  let β:=positiveAffineCut 0 A
  have b0:β 0=0:=by simp [β,positiveAffineCut]
  have bd:MDifferentiableAt RModel RModel β 0:=mdifferentiableAt_iff_differentiableAt.mpr (positiveAffineCut_hasDerivAt 0 A 0).differentiableAt
  have gβ:MDifferentiableAt RModel STModel γ (β 0):=b0.symm ▸ gd
  have j:HEq (velocity (γ ∘ β) 0) (A • velocity γ 0):=by
    apply HEq.trans (heq_of_eq (velocity_positiveAffineCut γ 0 A 0 gβ))
    change HEq ((A-0) • velocity γ (β 0)) (A • velocity γ 0)
    rw [sub_zero]
    have samev(r s:ℝ)(e:r=s):HEq (A • velocity γ r) (A • velocity γ s):=by cases e;rfl
    exact samev _ _ b0
  have cut:=H.two_genuine_original_spacetime_curves_with_future_timelike_difference_of_initial_physical_velocities_have_a_real_timelike_piece_between_their_forward_endpoints_for_every_sufficiently_short_time
    (γ 0) u (γ ∘ β) W (A • velocity γ 0) same (congrArg γ b0) ud (gβ.comp 0 bd) wj j strict
  have s:∀ᶠ t in 𝓝[>] (0:ℝ),β t<1:=bd.continuousAt.continuousWithinAt (isOpen_Iio.mem_nhds (show β 0<1 by rw [b0];norm_num))
  have pos:∀ᶠ t in 𝓝[>] (0:ℝ),0<β t:=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [β,positiveAffineCut,sub_zero,zero_add] using mul_pos ap (show 0<t from ht)
  have near:∀ᶠ t in 𝓝[>] (0:ℝ),β t∈J:=by
    have t:Tendsto β (𝓝[>] 0) (𝓝 (β 0)):=bd.continuousAt.continuousWithinAt
    rw [b0] at t;exact t j0
  obtain ⟨t,hcut,hC,ht,hu,jt⟩:=
    (cut.and (actual.and (pos.and (s.and near)))).exists
  have rest:=the_same_genuine_causal_or_null_curve_on_a_closed_parameter_interval_gives_an_actual_ambient_causal_piece_on_every_nondegenerate_closed_subinterval H.g H.timeDirection γ (a:=β t) (b:=1) ht.le hu le_rfl gc causal
  have push:=actual_ambient_piece_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction rest
  have interior:=hC ⟨β t,⟨ht,hu⟩,jt,Relation.TransGen.single hcut⟩
  exact ach (u t) (subset_closure interior) (γ 1) last (push.1 (u t) (Relation.TransGen.single hcut))
end
end EMClassification
#print axioms EMClassification.ClassificationInput.at_a_true_future_finite_horizon_edge_the_first_variation_excludes_a_return_using_only_the_initial_horizon_germ_and_the_original_ambient_causal_tail
