import TOD6_OTHER_END_ACTUAL_C30R_TWO_ACTUAL_REGISTERED_DOUBLE_LABELS_ON_THE_SAME_REAL_ORIENTED_AFFINE_GENERATOR_OF_THE_SAME_SIGN_MUST_COINCIDE_IN_THE_SEPARATED_COMPLETION_R8
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_STATIONARY_DIFFERENTIAL_ON_SPACETIME_PHASES_PRESERVES_REAL_ORIENTED_MAXIMAL_GENERATORS_AND_ANY_POSITIVE_RESCALE_AT_A_FIXED_PHYSICAL_EVENT_IS_ON_THE_SAME_ORIGINAL_GENERATOR
import TOD6_OTHER_END_ACTUAL_C30R_A_STATIONARY_RETURN_OF_ANY_ORDINARY_CUT_PHASE_ON_A_KNOWN_ORIGINAL_DOUBLE_RAY_FIXES_THE_SAME_SEPARATED_BIFURCATION_LABEL_AND_NOT_JUST_ITS_UNDERLYING_SPACETIME_POINT_R9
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

namespace ClassificationInput.ActualDoubleAxisMark
variable [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}
theorem the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(s:ℝ)(b:Bool)(A:H.ActualDoubleAxisMark l)
    (B:H.ActualDoubleAxisMark (H.actualSeparatedStationaryHomeomorph s l)):
    (∃c>0,H.stationaryPhase s (A.phase b)=phaseScale c (B.phase b)) ∧
      H.originalSameOrientedAffineGenerator (H.stationaryPhase s (A.phase b)) (B.phase b):=by
  have side:=H.the_original_stationary_transport_of_a_true_exterior_side_germ_carries_its_actual_closed_face_locally_into_the_closed_side_chosen_by_the_transported_label s l A.side B.side A.germ B.germ
  obtain ⟨start,_,_,_,data⟩:=(A.foot b).its_outgoing_clock_column_is_the_nonzero_true_null_initial_velocity_and_its_short_positive_ray_lies_on_the_original_selected_closed_side
  have tend:Tendsto (A.foot b).trueOutgoingCornerRay (𝓝 0) (𝓝 l.point):=by
    have init:=data.self_of_nhds.1.continuousAt.tendsto
    rw [start] at init
    exact init
  have closed:∀ᶠ t:ℝ in 𝓝 0,0<t→H.flow.eval s ((A.foot b).trueOutgoingCornerRay t)∈closure B.side:=by
    filter_upwards [tend.eventually side,data] with t tb w
    exact fun tp=>tb (w.2 tp).1.1
  obtain ⟨pos,mult⟩:=(A.foot b).the_original_stationary_differential_carries_the_true_outgoing_null_axis_of_each_selected_corner_to_a_strictly_positive_multiple_of_the_actual_receiving_axis s (B.foot b) closed
  let c:=deriv (fun t:ℝ=>((B.foot b).read (H.flow.eval s ((A.foot b).trueOutgoingCornerRay t))).2) 0
  have eq:H.stationaryPhase s (A.phase b)=phaseScale c (B.phase b):=by
    apply Prod.ext
    · rfl
    · exact mult
  exact ⟨⟨c,pos,eq⟩,H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator.1 _ _ c pos eq⟩
end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label
