import TOD6_OTHER_END_ACTUAL_C30R_EACH_REGISTERED_ORIGINAL_CORNER_FOOT_CHART_OWNS_THE_NONZERO_ACTUAL_NULL_RAY_AND_VELOCITY_OF_ITS_OUTGOING_CLOCK_R2
import TOD6_OTHER_END_ACTUAL_ONE_TRUE_SELECTED_CORNER_HORIZON_FOOT_CHART_WITH_ITS_OWN_LOCAL_READOUT_CLOSED_CLOCK_RADICAL_AND_POSITIVE_PHYSICAL_ANGULAR_METRIC_R2
import TOD6_OTHER_END_ACTUAL_ANY_REAL_CORNER_FOOT_READER_RECONSTRUCTS_EVERY_NEARBY_SELECTED_CLOSED_HORIZON_EVENT_AT_A_NONNEGATIVE_CLOCK_IN_THE_SAME_PHYSICAL_CHART_R3
import TOD6_OTHER_END_ACTUAL_BOTH_ACTUAL_CORNER_LIPS_HAVE_ONE_INTRINSIC_POSITIVE_DEFINITE_ANGULAR_METRIC_THROUGHOUT_A_FIXED_NATIVE_OPEN_ANGLE_ROOM_R6
import TOD6_OTHER_END_ACTUAL_ANY_CHOSEN_ACTUAL_CORNER_FOOT_FLOW_OWNS_ITS_FULL_METRIC_RADICAL_AND_IDENTICAL_ANGULAR_FORM_IN_ALL_NATIVE_SLOTS_ON_THE_ENTIRE_CLOSED_HALF_COLLAR_R2
import TOD6_OTHER_END_ACTUAL_POSITIVE_NATIVE_GAP_RETURNS_BOTH_TRUE_ORDINARY_HORIZONS_IN_THIS_SELECTED_CLOSED_SIDE_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_chosen_physical_foot_chart_at_this_original_selected_corner_has_its_own_center_clock_column_equal_to_the_actual_signed_native_null_axis_with_its_original_scale
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (ft:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (b:Bool) (side:Set M)
    (sr:∀ᶠ q in 𝓝 p,let z:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side ↔ D.lowerSpatialContinuation z.2<z.1 ∧ z.1<D.upperSpatialContinuation z.2):
    ∃C:D.ActualPhysicalFootChart b side,C.trueOutgoingClockColumn=chartBackward p p ((if b then (1:ℝ) else -1) • D.nativeCornerSheetNullAxis (if b then D.upperSpatialContinuation else D.lowerSpatialContinuation) 0):=by
  let V:=OriginalCornerTransversePlane D.axis
  let I:=𝓘(ℝ,V×ℝ)
  let e:=extChartAt STModel p
  let z:=e p
  let h:=if b then D.upperSpatialContinuation else D.lowerSpatialContinuation
  let f:=if b then H.Hplus else H.Hminus
  let c:=if b then H.HplusClosed else H.HminusClosed
  let u:=fun w:SpaceTimeModel=>(D.frame.symm (w-z)).2
  obtain ⟨J,R,rz,nat,inv,rev,j0,clock,edge,room⟩:=D.each_of_the_two_true_null_faces_of_this_selected_corner_owns_one_joint_actual_physical_flow_and_one_reading_map_recovering_both_original_angle_and_genuine_clock_from_each_nearby_spacetime_event ft b
  let F:=e.symm ∘ J
  let L:=fun q:M=>R (u (e q))
  have joint:=D.any_one_chosen_corner_foot_reader_recovers_all_nearby_events_on_its_true_selected_closed_horizon_with_its_own_nonnegative_clock_and_a_smooth_ambient_readout b side sr J R rz nat inv rev (edge.mono (fun _ a=>a.1))
  have ep:e.symm z=p:=e.left_inv (mem_extChartAt_source p)
  have F0:F 0=p:=(congrArg e.symm j0).trans ep
  have jc:ContinuousAt J (0:V×ℝ):=room.self_of_nhds.1.continuousAt
  have jt:Tendsto J (𝓝 (0:V×ℝ)) (𝓝 z):=by simpa only [j0] using jc.tendsto
  have uc:Continuous u:=continuous_snd.comp (D.frame.symm.continuous.comp (continuous_id.sub continuous_const))
  have uz:u z=0:=by change (D.frame.symm (z-z)).2=0;rw [sub_self,map_zero];rfl
  have ut:Tendsto (u ∘ J) (𝓝 (0:V×ℝ)) (𝓝 (0:SpaceModel)):=by simpa only [uz] using ((uc.tendsto z).comp jt)
  have readFlow:∀ᶠ a in 𝓝 (0:V×ℝ),L (F a)=a:=by
    filter_upwards [rev,room] with a eq w
    change R (u (e (e.symm (J a))))=a
    rw [e.right_inv w.2.1];exact eq.1
  have lip:∀ᶠ y in 𝓝 (0:V),F (y,0)=D.actualAngularLipImmersion y:=edge.mono (fun _ a=>a.2)
  have germ:∀ᶠ a in 𝓝 (0:V×ℝ),ContMDiffAt I STModel ∞ F a ∧ (0<a.2→F a∈f ∧ let Q:=mfderiv I STModel F a;H.g (F a) (Q (0,1)) (Q (0,1))=0):=by
    filter_upwards [room] with a A
    refine ⟨A.2.2.1,?_⟩
    intro pos
    obtain ⟨fd,_,_,nn⟩:=A.2.2.2 pos
    have col:=the_native_last_clock_column_of_a_joint_physical_sheet_chart_is_its_own_unrescaled_intrinsic_fixed_angle_spacetime_velocity F a.1 a.2 (A.2.2.1.mdifferentiableAt (by simp))
    refine ⟨fd,?_⟩
    change H.g (F a) (mfderiv I STModel F a (0,1)) (mfderiv I STModel F a (0,1))=0
    rw [←col];exact nn
  have sideF:∀ᶠ a in 𝓝 (0:V×ℝ),0<a.2→F a∈closure side ∧ F a∈c:=by
    filter_upwards [rev,ut.eventually D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner,ut.eventually (D.both_continued_physical_faces_over_every_nearby_positive_spatial_gap_own_the_actual_same_selected_side_label_through_its_own_closure side sr)] with a eq has members
    intro pos
    have hpos:0<D.actualContinuationGap (u (J a)):=has.mpr (eq.2.mpr pos)
    obtain ⟨up,down,uu,dd⟩:=members hpos
    have ir:F a=e.symm (D.nativeCornerSheetEvent h (u (J a))):=congrArg e.symm (nat a)
    rw [ir]
    cases b <;> first | exact ⟨down,dd.1⟩ | exact ⟨up,uu.1⟩
  obtain ⟨a,ap,form⟩:=D.each_already_chosen_true_two_sided_corner_foot_chart_has_the_clock_column_in_the_full_physical_radical_and_the_angular_columns_equal_to_its_own_genuine_lip_metric_all_the_way_to_time_zero b F lip germ
  obtain ⟨d,dp,positive⟩:=D.the_same_native_screen_metric_read_from_the_genuine_corner_immersion_is_positive_definite_in_all_directions_on_one_full_open_ball_of_original_angles
  let C:D.ActualPhysicalFootChart b side:=
    ⟨F,L,F0,joint.1,germ.mono (fun _ k=>k.1),joint.2.mono (fun _ k=>k.1),readFlow,joint.2.mono (fun _ k=>k.2),lip,sideF,min a d,lt_min ap dp,by
      intro y hy t ht
      obtain ⟨_,rad,eq⟩:=form y (ball_subset_ball (min_le_left _ _) hy) t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
      refine ⟨rad,eq,?_⟩
      intro v nz
      rw [eq v v]
      exact positive y (ball_subset_ball (min_le_right _ _) hy) v nz⟩
  refine ⟨C,?_⟩
  let a0:ℝ:=if b then 1 else -1
  have md:MDifferentiableAt I STModel F 0:=germ.self_of_nhds.1.mdifferentiableAt (by simp)
  have ed:MDifferentiableAt STModel STModel e (F 0):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by rw [F0];exact mem_chart_source _ _)
  have eq:(e∘F)=ᶠ[𝓝 (0:V×ℝ)] J:=room.mono (fun _ x=>e.right_inv x.2.1)
  have jet:fderiv ℝ (e∘F) 0 (0,1)=a0 • D.nativeCornerSheetNullAxis h 0:=by
    rw [eq.fderiv_eq];exact clock
  have row:chartForward p (F 0) (mfderiv I STModel F 0 (0,1))=a0 • D.nativeCornerSheetNullAxis h 0:=by
    rw [←jet,←mfderiv_eq_fderiv,mfderiv_comp 0 ed md];rfl
  rw [F0] at row
  exact (chartBackward_forward p p (mem_extChartAt_source p) _).symm.trans (congrArg (chartBackward p p) row)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_chosen_physical_foot_chart_at_this_original_selected_corner_has_its_own_center_clock_column_equal_to_the_actual_signed_native_null_axis_with_its_original_scale
