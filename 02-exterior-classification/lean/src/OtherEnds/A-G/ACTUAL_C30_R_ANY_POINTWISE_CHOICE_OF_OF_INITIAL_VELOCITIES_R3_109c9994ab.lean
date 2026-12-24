import TOD6_OTHER_END_ACTUAL_C30R_ONE_TRUE_OBSERVER_ON_THE_WHOLE_COMPACT_MIXED_EDGE_PAYS_THE_ORDINARY_GERM_OF_THE_PHYSICAL_STATIONARY_AFFINE_TRANSITION_R4

import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_SMOOTH_OBSERVER_NORMALIZATION_OF_AN_ORDINARY_NATIVE_RAY_IS_A_POSITIVE_MULTIPLE_OF_EVERY_ORIENTED_INTRINSIC_MARK_ON_BOTH_TIME_ORIENTATIONS

import TOD6_OTHER_END_ACTUAL_C30R_EVERY_POINT_OF_ONE_OPEN_TRUE_ORDINARY_NATIVE_NULL_SHEET_HAS_AN_ACTUAL_ORIENTED_OR_REVERSED_GENERATOR_GERM_OF_THE_SAME_PHYSICAL_CLOCK_R3

import TOD6_OTHER_END_ACTUAL_THE_JOINT_NATIVE_MOTION_OF_ORIGINAL_ORDINARY_HORIZON_GENERATOR_LABELS_OBEYS_THE_TRUE_LOCAL_KILLING_GROUP_LAW_SIMULTANEOUSLY_IN_BOTH_TIME_PARAMETERS_AND_IN_THE_LABEL_WITHOUT_AN_INVARIANT_SECTION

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

namespace OriginalNormalizedSmoothNullLeafRoom

theorem an_arbitrarily_chosen_intrinsic_generator_on_the_genuine_ordinary_section_retains_original_stationary_affine_incidence_to_its_true_receiving_label_even_without_any_continuity_or_smoothness_of_the_initial_mark_selection
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)
    (C:Set M)(compact:IsCompact C)(inside:p∈C)(ordinary:p∈H.Hplus)
    (f:(ℝ×ℝ)→ℝ)(zero:f 0=0)(smooth:ContDiffAt ℝ ∞ f 0)
    (k:(ℝ×ℝ)→SpaceTimeModel):
    let E:=OriginalOneSheetWidePlane;let J:=A.actualTimeAngleSweep
    let q:=fun y:ℝ×ℝ=>J (f y,y)
    let P:=fun a:E=>(A.read (H.flow.eval a.1 (J (0,a.2)))).2.1
    (∀ᶠ y in 𝓝 (0:ℝ×ℝ),q y∈C ∧ q y∈H.Hplus ∧ H.trueOrientedOrdinaryHorizonVelocity (q y) (k y))→
    ∀ᶠ a in 𝓝 (0:E),H.originalSameOrientedAffineGenerator (H.stationaryPhase a.1 (q a.2,k a.2)) (q (P a),k (P a)):=by
  intro E J q P initials
  obtain ⟨W,wt,_,paid⟩:=H.the_actual_smooth_observer_on_the_entire_compact_physical_edge_supplies_the_genuine_smooth_affine_stationary_recut_in_every_ordinary_chart_even_if_the_other_labels_are_bifurcating C compact
  let f0:=fun y:ℝ×ℝ=>(f y,y)
  let vel:=fun a:E=>velocity (fun t:ℝ=>J (t,a.2)) a.1
  let K:=fun y:ℝ×ℝ=>(q y,horizonObserverNormalize (H.g (q y)) (vel (f0 y)) (W (q y)))
  obtain ⟨τ,d,_,_,physical⟩:=paid p inside ordinary A f zero smooth
  have ft:Tendsto f0 (𝓝 (0:ℝ×ℝ)) (𝓝 (0:E)):=
    (show Tendsto f (𝓝 (0:ℝ×ℝ)) (𝓝 0) from zero ▸ smooth.continuousAt.tendsto).prodMk_nhds tendsto_id
  have rd:=A.at_every_point_of_the_same_true_ordinary_open_native_sheet_its_actual_clock_velocity_supplies_the_oriented_horizon_mark_in_one_of_the_two_physical_directions
  have agree:∀ᶠ y in 𝓝 (0:ℝ×ℝ),H.originalSameOrientedAffineGenerator (K y) (q y,k y):=by
    filter_upwards [initials,ft.eventually rd] with y gr axis
    exact (H.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation (q y) gr.2.1 (k y) (vel (f0 y)) (W (q y)) gr.2.2 axis (wt _ gr.1)).2.1
  obtain ⟨pc,id,_,_⟩:=A.the_jointly_smooth_native_ordinary_screen_motion_satisfies_the_original_Killing_group_law_as_a_single_germ_in_two_times_and_the_angle_even_though_its_section_may_move
  have p0:P (0:E)=0:=id.self_of_nhds
  have cp:ContinuousAt P (0:E):=pc.self_of_nhds.continuousAt
  have pt:Tendsto P (𝓝 (0:E)) (𝓝 (0:ℝ×ℝ)):=p0 ▸ cp.tendsto
  have snd:Tendsto (Prod.snd:E→ℝ×ℝ) (𝓝 (0:E)) (𝓝 (0:ℝ×ℝ)):=continuous_snd.tendsto 0
  have eq:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
  filter_upwards [physical,snd.eventually agree,pt.eventually agree] with a step source dest
  have first:=H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator.2 _ _ a.1 source
  have middle:H.originalSameOrientedAffineGenerator (H.stationaryPhase a.1 (K a.2)) (K (P a)):=⟨τ a,step.2.1,d a,step.1,step.2.2⟩
  exact eq.trans (eq.symm first) (eq.trans middle dest)

end OriginalNormalizedSmoothNullLeafRoom
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.an_arbitrarily_chosen_intrinsic_generator_on_the_genuine_ordinary_section_retains_original_stationary_affine_incidence_to_its_true_receiving_label_even_without_any_continuity_or_smoothness_of_the_initial_mark_selection
