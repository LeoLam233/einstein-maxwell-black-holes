import TOD6_OTHER_END_ACTUAL_C30R_ORIGINAL_STATIONARY_TRANSLATION_OF_A_GENUINE_SEPARATED_CORNER_CARRIES_EACH_REGISTERED_OUTGOING_PHASE_TO_THE_SAME_TRUE_AFFINE_GENERATOR_IN_ANY_INDEPENDENTLY_CHOSEN_RECEIVING_FOOT_CHART_R8
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_POSITIVE_NULL_PAIR_FIXES_THE_OTHER_NORMAL_SCALE_AND_THE_TRUE_STATIONARY_MAP_ACTS_RECIPROCALLY_AFTER_THIS_PHYSICAL_NORMALIZATION_R7
import TOD6_OTHER_END_ACTUAL_THE_TWO_GENUINE_SELECTED_OUTGOING_NULL_AXES_AT_A_DOUBLE_EDGE_POINT_ARE_OPPOSITELY_TIME_ORIENTED_IN_THE_ORIGINAL_SPACETIME_AND_THEIR_TRUE_PHYSICAL_MIXED_PAIRING_IS_STRICTLY_POSITIVE_R3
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

def gaugedOutgoing {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}(A:H.ActualDoubleAxisMark l)(f:ℝ):SpaceTimeModel:=
  f • (A.phase true).2
def gaugedIncoming {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}(A:H.ActualDoubleAxisMark l)(f:ℝ):SpaceTimeModel:=
  (2*H.g l.point (A.gaugedOutgoing f) (A.phase false).2)⁻¹ • (A.phase false).2

theorem each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis
    {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}(A:H.ActualDoubleAxisMark l)(f:ℝ)(fp:0<f):
    0<H.g l.point (A.gaugedOutgoing f) (A.phase false).2 ∧
      H.g l.point (A.gaugedOutgoing f) (A.gaugedIncoming f)=1/2:=by
  let G:ChartBilinear:=H.g l.point
  let k:=(A.phase true).2;let n:=(A.phase false).2
  have positive:=A.room.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing A.orientation
  have raw:0<G k n:=by
    change 0<H.g l.point (A.foot true).trueOutgoingClockColumn (A.foot false).trueOutgoingClockColumn
    rw [A.column true,A.column false]
    simpa only [ite_true,Bool.false_eq_true,ite_false,neg_neg] using positive.2.2.2.2
  have half:G (f • k) n=f*G k n:=congrArg (fun z:SpaceTimeModel→L[ℝ]ℝ=>z n) (G.map_smul f k)
  have strict:0<G (f • k) n:=half.symm ▸ mul_pos fp raw
  refine ⟨strict,?_⟩
  let v:=f • k
  let t:=G v n
  change G v ((2*t)⁻¹ • n)=1/2
  have read:G v ((2*t)⁻¹ • n)=(2*t)⁻¹*t:=(G v).map_smul _ _
  rw [read];field_simp [show t≠0 from strict.ne']

/-- The two gauges are allowed to come from independent marked rooms. The scalar is
positive by the geometric orientation of the two original null axes, not by a choice
of sign after identifying an ambient bifurcation point. -/
theorem the_two_independently_gauged_actual_axes_at_the_genuine_translated_separated_label_have_positive_reciprocal_normal_transport_for_the_original_Killing_map
    {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}(A:H.ActualDoubleAxisMark l)(s:ℝ)
    (B:H.ActualDoubleAxisMark (H.actualSeparatedStationaryHomeomorph s l))(f h:ℝ)(fp:0<f)(hp:0<h):
    H.g l.point (A.gaugedOutgoing f) (A.gaugedIncoming f)=1/2 ∧
      H.g (H.flow.eval s l.point) (B.gaugedOutgoing h) (B.gaugedIncoming h)=1/2 ∧
      ∃a:ℝ,0<a ∧ H.framePush s l.point (A.gaugedOutgoing f)=a • B.gaugedOutgoing h ∧
        H.framePush s l.point (A.gaugedIncoming f)=a⁻¹ • B.gaugedIncoming h:=by
  obtain ⟨src,sm⟩:=A.each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis f fp
  obtain ⟨tgt,tm⟩:=B.each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis h hp
  obtain ⟨⟨c,cp,e⟩,_⟩:=the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label l s true A B
  obtain ⟨⟨b,bp,eb⟩,_⟩:=the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label l s false A B
  let F:SpaceTimeModel→L[ℝ]SpaceTimeModel:=H.framePush s l.point
  let k:=(A.phase true).2;let n:=(A.phase false).2
  let v:=(B.phase true).2;let w:=(B.phase false).2
  have ek:F k=c • v:=congrArg Prod.snd e
  have en:F n=b • w:=congrArg Prod.snd eb
  let a:=f*c/h
  have ratio:a*h=f*c:=div_mul_cancel₀ _ hp.ne'
  have ap:0<a:=div_pos (mul_pos fp cp) hp
  have upper:F (A.gaugedOutgoing f)=a • B.gaugedOutgoing h:=calc
    F (f • k)=f • F k:=F.map_smul _ _
    _=(f*c) • v:=by rw [ek,smul_smul]
    _=a • (h • v):=by rw [smul_smul,ratio]
  have normalized:=H.the_true_positive_pair_of_original_null_columns_normalizes_the_second_one_by_its_physical_metric_and_forces_the_reciprocal_scale_at_its_stationary_translate s l.point (A.gaugedOutgoing f) n (B.gaugedOutgoing h) w a b ap bp src tgt upper en
  exact ⟨sm,tm,a,ap,upper,normalized.2.2.2.2⟩

end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.the_two_independently_gauged_actual_axes_at_the_genuine_translated_separated_label_have_positive_reciprocal_normal_transport_for_the_original_Killing_map
