import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ACTUAL_DIFFERENTIABLE_SPACETIME_CURVE_WITH_THE_TRUE_UPPER_OR_LOWER_OUTGOING_CORNER_VELOCITY_ENTERS_ORIGINAL_END_CHRONOLOGY_IMMEDIATELY_WITHOUT_ASSUMING_IT_STAYS_ON_A_HORIZON_R5
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_MAXIMAL_AFFINE_OUTGOING_NULL_RAY_WITH_A_VISIBLE_RIGHT_GERM_CANNOT_MEET_THE_OPPOSITE_ORIGINAL_CLOSED_HORIZON_AT_ANY_ACTUALLY_ATTAINED_LATER_PARAMETER_R4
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

open ClassificationInput in
theorem ClassificationInput.OriginalOneSideCornerJetBox.the_two_actual_outgoing_maximal_affine_generators_have_no_second_physical_bifurcation_point_at_any_positive_attained_parameter_without_a_global_face_assumption
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}(D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))(up:Bool):
    let G:=coordTensor H.g p;let z:=extChartAt STModel p p
    let K:= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)) z
    let N:= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)) z
    let v:=chartBackward p p (if up then K else -N)
    ∀T∈H.originalCenteredAffineDomain (p,v),0<T→
      (H.originalCenteredAffinePhase (p,v) T).1∉(if up then H.HminusClosed else H.HplusClosed):=by
  intro G z K N v T ht pos
  let a:M×SpaceTimeModel:=(p,v)
  let R:=H.originalCenteredAffinePhase a
  let c:=fun s:ℝ=>(R s).1
  have uL:=D.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing future
  have upperEq:H.g p (chartBackward p p K) (chartBackward p p K)=0:=uL.1
  have lowerEq:H.g p (chartBackward p p (-N)) (chartBackward p p (-N))=0:=by
    simp only [N,neg_neg]
    exact uL.2.1
  have en:H.flightEnergy a=0:=by
    change H.g p v v=0
    cases b:up
    · have rd:v=chartBackward p p (-N):=by simp only [v,b,Bool.false_eq_true,ite_false]
      rw [rd];exact lowerEq
    · have rd:v=chartBackward p p K:=by simp only [v,b,ite_true]
      rw [rd];exact upperEq
  have direct:if up then H.flightDirection a<0 else 0<H.flightDirection a:=by
    cases b:up
    · change 0<H.g p v (H.timeDirection p)
      have lb:0<H.g p (chartBackward p p (-N)) (H.timeDirection p):=by
        have ppos:=uL.2.2.2.1.2
        simpa only [N,neg_neg,map_neg,neg_apply,neg_lt_zero] using ppos
      simpa only [v,b,Bool.false_eq_true,ite_false] using lb
    · change H.g p v (H.timeDirection p)<0
      simpa only [v,b,ite_true,K] using uL.2.2.1.2
  obtain ⟨P,hP⟩:=ht
  have ht':T∈H.originalCenteredAffineDomain a:=⟨P,hP⟩
  have init:(0:ℝ)∈H.originalCenteredAffineDomain a:=⟨P,P.zero⟩
  obtain ⟨_,_,start,_,geom⟩:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity a
  have c0:c 0=p:=congrArg Prod.fst start
  have d:MDifferentiableAt RModel STModel c 0:=(geom 0 init).physical_jet.1
  have actual:velocity c 0=v:=((geom 0 init).physical_jet.2).trans (congrArg Prod.snd start)
  have coordinate:chartForward p (c 0) (velocity c 0)=if up then K else -N:=by
    calc
      _=chartForward p (c 0) v:=congrArg (chartForward p (c 0)) actual
      _=chartForward p p v:=congrArg (fun q=>chartForward p q v) c0
      _=if up then K else -N:=chartForward_backward p p (mem_extChartAt_source p) _
  have visible:=D.every_true_spacetime_curve_with_the_outgoing_upper_or_lower_corner_jet_is_immediately_visible_from_the_original_end_in_the_correct_direction_even_without_any_sheet_invariance future up c c0 d coordinate
  exact H.no_actual_finite_positive_parameter_on_the_true_signed_maximal_null_geodesic_reaches_the_other_closed_horizon_once_the_initial_right_germ_sees_the_original_end a up en direct visible T ht' pos
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_two_actual_outgoing_maximal_affine_generators_have_no_second_physical_bifurcation_point_at_any_positive_attained_parameter_without_a_global_face_assumption
