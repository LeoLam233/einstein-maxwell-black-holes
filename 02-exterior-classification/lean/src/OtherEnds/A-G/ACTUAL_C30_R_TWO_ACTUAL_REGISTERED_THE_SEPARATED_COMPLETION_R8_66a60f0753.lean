import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_PHYSICAL_DOUBLE_LABEL_OWNS_ONE_ORIGINAL_SIGNED_OUTGOING_AXIS_MARK_WITH_ITS_OPEN_DOC_GERM_GENUINE_TWO_FOOT_CURVES_AND_SAME_SIGNED_MAXIMAL_RAY_EXCLUSION_R4
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_OUTGOING_MAXIMAL_AFFINE_GEODESIC_FROM_EITHER_NULL_AXIS_OF_ANY_ACTUAL_ORIGINAL_CORNER_HAS_NO_SECOND_PHYSICAL_BIFURCATION_POINT_AT_ANY_ATTAINED_POSITIVE_TIME_R7
import TOD6_OTHER_END_ACTUAL_C30R_TWO_DOUBLE_ORIGIN_LAUNCHES_OF_THE_SAME_ORIENTED_ORIGINAL_MAXIMAL_NULL_GENERATOR_MUST_BE_THE_SAME_PHYSICAL_EVENT_AND_POSITIVE_RAY_EVEN_IF_MATCHED_AT_DIFFERENT_INTERIOR_TIMES_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_COMMON_OUTGOING_PHYSICAL_AXIS_DIRECTION_AT_A_DOUBLE_EVENT_FORCES_THE_OTHER_TRUE_DOC_LIP_TO_BE_THE_SAME_SEPARATED_ORIGINAL_LABEL_NOT_ONLY_THE_SAME_PROJECTED_POINT_R4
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
variable {l m:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
def phase (A:H.ActualDoubleAxisMark l)(b:Bool):M×SpaceTimeModel:=(l.point,(A.foot b).trueOutgoingClockColumn)
theorem the_positive_half_of_its_genuine_physical_axis_never_meets_another_actual_double_event
    (A:H.ActualDoubleAxisMark l)(b:Bool):∀t∈H.originalCenteredAffineDomain (A.phase b),0<t→
    (H.originalCenteredAffinePhase (A.phase b) t).1∉H.HplusClosed∩H.HminusClosed:=by
  have z:=A.room.the_two_actual_outgoing_maximal_affine_generators_have_no_second_physical_bifurcation_point_at_any_positive_attained_parameter_without_a_global_face_assumption A.orientation b
  intro t ht tp dbl
  have go: (H.originalCenteredAffinePhase (A.phase b) t).1∉(if b then H.HminusClosed else H.HplusClosed):=by
    have eq:=A.column b
    dsimp only [phase] at ht ⊢
    rw [eq] at ht ⊢
    exact z t ht tp
  cases h:b
  · exact go (by simpa only [h,Bool.false_eq_true,ite_false] using dbl.1)
  · exact go (by simpa only [h,ite_true] using dbl.2)

theorem equality_of_the_true_oriented_maximal_affine_generators_for_two_actual_same_sign_double_labels_forces_equality_of_the_separated_labels_not_merely_the_physical_origins
    [T2Space M](A:H.ActualDoubleAxisMark l)(B:H.ActualDoubleAxisMark m)(b:Bool)
    (lo:l.point∈H.HplusClosed∩H.HminusClosed)(mo:m.point∈H.HplusClosed∩H.HminusClosed)
    (same:H.originalSameOrientedAffineGenerator (A.phase b) (B.phase b)):l=m:=by
  have um:=H.the_true_oriented_maximal_affine_generator_has_only_one_original_origin_and_positive_ray_once_each_candidate_outward_launch_cannot_reach_another_closed_origin _ (A.phase b) (B.phase b) lo mo (A.the_positive_half_of_its_genuine_physical_axis_never_meets_another_actual_double_event b) (B.the_positive_half_of_its_genuine_physical_axis_never_meets_another_actual_double_event b) same
  have base:l.point=m.point:=um.1
  obtain ⟨h,hp,phaseEq,_⟩:=um.2
  let f:ℝ→M:=(B.foot b).trueOutgoingCornerRay
  have r:=(B.foot b).its_outgoing_clock_column_is_the_nonzero_true_null_initial_velocity_and_its_short_positive_ray_lies_on_the_original_selected_closed_side
  have c0:f 0=l.point:=r.1.trans base.symm
  have md:MDifferentiableAt RModel STModel f 0:=r.2.2.2.2.self_of_nhds.1
  have side:∀ᶠ t:ℝ in 𝓝[>] 0,f t∈closure B.side:=by
    filter_upwards [r.2.2.2.2.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t a ht
    exact (a.2 (show 0<t from ht)).1.1
  apply A.room.a_second_label_at_the_same_physical_event_with_a_true_positive_axis_arc_in_its_own_side_closure_is_the_same_actual_separated_label l m base A.orientation A.side B.side A.germ B.germ A.inside B.inside A.sideRead b h⁻¹ (inv_pos.mpr hp) f c0 md side
  let s:=l.point;let k:SpaceTimeModel:=(A.foot b).trueOutgoingClockColumn;let n:SpaceTimeModel:=(B.foot b).trueOutgoingClockColumn
  have kn:k=h • n:=congrArg Prod.snd phaseEq
  have nk:n=h⁻¹ • k:=by rw [kn,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  have physical:chartForward s (f 0) (velocity f 0)=n:=calc
    _=chartForward s (f 0) n:=congrArg (chartForward s (f 0)) r.2.1
    _=chartForward s s n:=congrArg (fun q=>chartForward s q n) c0
    _=n:=center_forward s _
  rw [physical,nk]
  have col:=A.column b
  have idr(v:SpaceTimeModel):chartBackward s s v=v:=(congrArg (chartBackward s s) (center_forward s v).symm).trans (chartBackward_forward s s (mem_extChartAt_source s) v)
  exact congrArg (fun v:SpaceTimeModel=>h⁻¹ • v) (col.trans (idr _))
end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.equality_of_the_true_oriented_maximal_affine_generators_for_two_actual_same_sign_double_labels_forces_equality_of_the_separated_labels_not_merely_the_physical_origins
