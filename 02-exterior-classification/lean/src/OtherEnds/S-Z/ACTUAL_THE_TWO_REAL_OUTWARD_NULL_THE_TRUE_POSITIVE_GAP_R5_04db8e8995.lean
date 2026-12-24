import TOD6_OTHER_END_ACTUAL_THE_GENUINE_PHYSICAL_GRADIENT_OF_EACH_ACTUAL_CORNER_GRAPH_DEFINING_HEIGHT_IS_EXACTLY_ITS_OWN_RAISED_NULL_CONORMAL_AT_THAT_SAME_GRAPH_EVENT_R4
import TOD6_OTHER_END_ACTUAL_A_TRUE_SMOOTH_OUTWARD_GENERATOR_WITH_POSITIVE_DERIVATIVE_OF_THE_SAME_CORNER_GAP_HAS_A_JOINT_LOCAL_FLOW_WHOSE_TIME_SIGN_IS_EXACTLY_THE_GAP_SIGN_AT_EVERY_ACTUAL_LIP_START_R2
import TOD6_OTHER_END_ACTUAL_ON_EACH_ORIGINAL_SELECTED_PHYSICAL_CORNER_THE_FUTURE_UPPER_AND_PAST_LOWER_NULL_AXES_BOTH_ENTER_THE_REAL_POSITIVE_GAP_STRICTLY_AND_ARE_TRANSVERSE_TO_THE_SAME_TRUE_CORNER_SURFACE_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CONTINUED_GAP_POSITIVE_GERM_R4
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_same_original_corner_lip_has_both_outward_native_null_flows_with_true_positive_gap_increase_and_no_second_lip_crossing_on_one_uniform_time_box
    [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))):
    let A:=D.nativeSpatialNullAxis D.upperSpatialContinuation
    let B:=fun x=> -D.nativeSpatialNullAxis D.lowerSpatialContinuation x
    let q:=D.actualContinuationGap
    ∀X∈({A,B}:Set (SpaceModel→SpaceModel)),∃d>0,∃P:SpaceModel×ℝ→SpaceModel,∀x∈ball 0 d,
      P (x,0)=x ∧
      (∀t∈Ioo (-d) d,ContDiffAt ℝ ∞ P (x,t) ∧ HasDerivAt (fun s:ℝ=>P (x,s)) (X (P (x,t))) t) ∧
      StrictMonoOn (fun t:ℝ=>q (P (x,t))) (Ioo (-d) d) ∧
      (q x=0→∀t∈Ioo (-d) d,(0<q (P (x,t)) ↔ 0<t) ∧ (q (P (x,t))=0 ↔ t=0)):=by
  intro A B q
  let u:=D.upperSpatialContinuation
  let l:=D.lowerSpatialContinuation
  let z:=extChartAt STModel p p
  let G:=coordTensor H.g p
  have smooth:=D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ
  have top:∀ᶠ x in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ u x ∧ ContDiffAt ℝ ∞ (D.nativeSpatialNullAxis u) x:=smooth.mono fun x h=>h u (by simp [u])
  have low:∀ᶠ x in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ l x ∧ ContDiffAt ℝ ∞ (D.nativeSpatialNullAxis l) x:=smooth.mono fun x h=>h l (by simp [l])
  have ud:DifferentiableAt ℝ u 0:=top.self_of_nhds.1.differentiableAt (by simp)
  have ld:DifferentiableAt ℝ l 0:=low.self_of_nhds.1.differentiableAt (by simp)
  have uq:ContDiffAt ℝ 1 q 0:=(top.self_of_nhds.1.sub low.self_of_nhds.1).of_le (by simp)
  have dq:fderiv ℝ q 0=fderiv ℝ u 0-fderiv ℝ l 0:=(ud.hasFDerivAt.sub ld.hasFDerivAt).fderiv
  have point:=D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have tt:D.timeActualLip 0=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
  have u0:u 0=0:=by simpa only [D.spatialActualLip_zero,tt,u] using point.1.symm
  have l0:l 0=0:=by simpa only [D.spatialActualLip_zero,tt,l] using point.2.symm
  have base(h:SpaceModel→ℝ)(h0:h 0=0):D.nativeCornerSheetEvent h 0=z:=by
    change z+D.frame (h 0,0)=z;rw [h0,←Prod.zero_eq_mk,map_zero,add_zero]
  have ur: D.nativeCornerSheetNullAxis u 0= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ u 0)) z:=
    (D.the_actual_native_sheet_field_defined_by_its_own_ambient_graph_height_is_exactly_the_metric_dual_of_that_same_graphs_written_conormal_at_every_smooth_graph_event u 0 ud).2.trans (congrArg (fun z=> -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ u 0)) z) (base u u0))
  have lr: D.nativeCornerSheetNullAxis l 0= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ l 0)) z:=
    (D.the_actual_native_sheet_field_defined_by_its_own_ambient_graph_height_is_exactly_the_metric_dual_of_that_same_graphs_written_conormal_at_every_smooth_graph_event l 0 ld).2.trans (congrArg (fun z=> -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ l 0)) z) (base l l0))
  obtain ⟨_,upper,lower⟩:=D.at_its_true_corner_the_two_outward_null_axes_strictly_increase_the_same_actual_height_gap_instead_of_skimming_the_common_intersection future
  have upperSign:0<fderiv ℝ q 0 (A 0):=by
    change 0<fderiv ℝ q 0 (D.frame.symm (D.nativeCornerSheetNullAxis u 0)).2
    rw [dq,ur];exact upper
  have lowerSign:0<fderiv ℝ q 0 (B 0):=by
    change 0<fderiv ℝ q 0 (-(D.frame.symm (D.nativeCornerSheetNullAxis l 0)).2)
    rw [dq,lr]
    simpa only [map_neg,Prod.snd_neg] using lower
  intro X hx
  rcases (show X=A ∨ X=B from by simpa only [mem_insert_iff,mem_singleton_iff] using hx) with rfl|rfl
  · exact a_uniform_true_local_generator_flow_with_positive_derivative_of_the_same_height_gap_enters_the_selected_open_side_for_positive_times_and_leaves_it_for_negative_times_at_every_lip_start A q 0 (top.mono (fun _ h=>h.2)) uq upperSign
  · exact a_uniform_true_local_generator_flow_with_positive_derivative_of_the_same_height_gap_enters_the_selected_open_side_for_positive_times_and_leaves_it_for_negative_times_at_every_lip_start B q 0 (low.mono (fun _ h=>h.2.neg)) uq lowerSign
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_same_original_corner_lip_has_both_outward_native_null_flows_with_true_positive_gap_increase_and_no_second_lip_crossing_on_one_uniform_time_box
