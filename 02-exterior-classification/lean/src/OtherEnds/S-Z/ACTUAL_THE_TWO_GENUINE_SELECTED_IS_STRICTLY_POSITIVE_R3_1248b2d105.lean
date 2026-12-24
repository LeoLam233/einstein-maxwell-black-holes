import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_FUTURE_TIMELIKE_OBSERVERS_TEST_THE_SAME_ORIGINAL_CAUSAL_TIME_ORIENTATION_FOR_EVERY_VECTOR_IN_THE_CLOSED_LIGHT_CONE_R2
import TOD6_OTHER_END_ACTUAL_ON_EACH_ORIGINAL_SELECTED_PHYSICAL_CORNER_THE_FUTURE_UPPER_AND_PAST_LOWER_NULL_AXES_BOTH_ENTER_THE_REAL_POSITIVE_GAP_STRICTLY_AND_ARE_TRANSVERSE_TO_THE_SAME_TRUE_CORNER_SURFACE_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))):
    let G:=coordTensor H.g p
    let z:=extChartAt STModel p p
    let n:=originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let h:=originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    let k:=chartBackward p p (-chartGradient G h z)
    let l:=chartBackward p p (chartGradient G n z)
    H.g p k k=0 ∧ H.g p l l=0 ∧ FutureCausal H.g H.timeDirection p k ∧
      FutureCausal H.g H.timeDirection p (-l) ∧ 0<H.g p k l:=by
  intro G z n h k l
  let U:= -chartGradient G h z
  let L:= -chartGradient G n z
  let T:=D.frame (1,0)
  let fromChart:=chartBackward p p
  have old(a b:SpaceTimeModel):chartB G z a b=H.g p (fromChart a) (fromChart b):=chartB_read_at_source H.g p p (mem_extChartAt_source p) a b
  have matchL:fromChart L= -l:=by change chartBackward p p (-chartGradient G n z)= -(chartBackward p p (chartGradient G n z));rw [map_neg]
  obtain ⟨_,_,ln,un,lc,uc,_,_⟩:=D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  have k0:H.g p k k=0:=(old U U).symm.trans un
  have lN:H.g p (-l) (-l)=0:=by rw [←matchL];exact (old L L).symm.trans ln
  have l0:H.g p l l=0:=by simpa only [map_neg,neg_apply,neg_neg] using lN
  have kF:=H.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction p k (fromChart T) future k0.le ((old U T) ▸ uc.2)
  have lF:FutureCausal H.g H.timeDirection p (-l):=by
    apply H.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction p (-l) (fromChart T) future lN.le
    rw [←matchL];exact (old L T) ▸ lc.2
  have cmp:chartB G z L U<0:=(D.at_its_true_corner_the_two_outward_null_axes_strictly_increase_the_same_actual_height_gap_instead_of_skimming_the_common_intersection future).1
  have flip:chartB G z U L<0:=(chartB_symm H.g H.lorentz p z L U) ▸ cmp
  have less:H.g p k (-l)<0:=by rw [←matchL];exact (old U L) ▸ flip
  rw [map_neg,neg_lt_zero] at less
  exact ⟨k0,l0,kF,lF,less⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing
