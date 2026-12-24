import TOD6_OTHER_END_ACTUAL_C30R_TWO_ACTUAL_REGISTERED_DOUBLE_LABELS_ON_THE_SAME_REAL_ORIENTED_AFFINE_GENERATOR_OF_THE_SAME_SIGN_MUST_COINCIDE_IN_THE_SEPARATED_COMPLETION_R8
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_STATIONARY_DIFFERENTIAL_ON_SPACETIME_PHASES_PRESERVES_REAL_ORIENTED_MAXIMAL_GENERATORS_AND_ANY_POSITIVE_RESCALE_AT_A_FIXED_PHYSICAL_EVENT_IS_ON_THE_SAME_ORIGINAL_GENERATOR
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_STATIONARY_DIFFERENTIAL_CARRIES_EACH_ORIGINAL_OUTGOING_CORNER_AXIS_TO_A_STRICTLY_POSITIVE_MULTIPLE_OF_THE_RECEIVING_AXIS_R9
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_STATIONARY_LIFT_OF_A_SEPARATED_LABEL_CARRIES_ITS_TRUE_LOCAL_SIDE_CLOSURE_TO_THE_RECEIVING_SIDE_CLOSURE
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
theorem translating_the_cut_phase_of_a_true_bifurcation_generator_back_to_its_original_oriented_ray_forces_its_stationary_transport_to_fix_the_separated_origin_itself
    [T2Space M](l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(s:ℝ)(b:Bool)
    (A:H.ActualDoubleAxisMark l)(B:H.ActualDoubleAxisMark (H.actualSeparatedStationaryHomeomorph s l))
    (lo:l.point∈H.HplusClosed∩H.HminusClosed)(q:M×SpaceTimeModel)
    (onRay:H.originalSameOrientedAffineGenerator (A.phase b) q)
    (returned:H.originalSameOrientedAffineGenerator q (H.stationaryPhase s q)):
    H.actualSeparatedStationaryHomeomorph s l=l:=by
  let m:=H.actualSeparatedStationaryHomeomorph s l
  have base:m.point=H.flow.eval s l.point:=rfl
  have mo:m.point∈H.HplusClosed∩H.HminusClosed:=⟨H.actual_Hplus_closed_stationary s lo.1,H.actual_Hminus_closed_stationary s lo.2⟩
  have side:=H.the_original_stationary_transport_of_a_true_exterior_side_germ_carries_its_actual_closed_face_locally_into_the_closed_side_chosen_by_the_transported_label s l A.side B.side A.germ B.germ
  obtain ⟨c0,_,_,_,g⟩:=(A.foot b).its_outgoing_clock_column_is_the_nonzero_true_null_initial_velocity_and_its_short_positive_ray_lies_on_the_original_selected_closed_side
  have reach:Tendsto (A.foot b).trueOutgoingCornerRay (𝓝 0) (𝓝 l.point):=by
    have actual:=g.self_of_nhds.1.continuousAt.tendsto
    rw [c0] at actual
    exact actual
  have hside:∀ᶠ t:ℝ in 𝓝 0,0<t→H.flow.eval s ((A.foot b).trueOutgoingCornerRay t)∈closure B.side:=by
    filter_upwards [reach.eventually side,g] with t r w;exact fun h=>r (w.2 h).1.1
  obtain ⟨pos,mult⟩:=(A.foot b).the_original_stationary_differential_carries_the_true_outgoing_null_axis_of_each_selected_corner_to_a_strictly_positive_multiple_of_the_actual_receiving_axis s (B.foot b) hside
  have real:=H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator
  have seen:H.originalSameOrientedAffineGenerator (H.stationaryPhase s (A.phase b)) (B.phase b):=real.1 _ _ _ pos (Prod.ext base.symm mult)
  have trans:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
  have after:=real.2 _ _ s onRay
  have coincide:H.originalSameOrientedAffineGenerator (A.phase b) (B.phase b):=trans.trans (trans.trans (trans.trans onRay returned) (trans.symm after)) seen
  exact (A.equality_of_the_true_oriented_maximal_affine_generators_for_two_actual_same_sign_double_labels_forces_equality_of_the_separated_labels_not_merely_the_physical_origins B b lo mo coincide).symm
end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.translating_the_cut_phase_of_a_true_bifurcation_generator_back_to_its_original_oriented_ray_forces_its_stationary_transport_to_fix_the_separated_origin_itself
