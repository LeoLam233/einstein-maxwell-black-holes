import TOD6_OTHER_END_ACTUAL_THE_SAME_UNIQUE_SHEET_RETURN_TIME_IS_SMOOTH_AT_EVERY_POINT_OF_ONE_ORIGINAL_NEIGHBORHOOD_WHEN_THE_TRUE_CUT_AND_FLOW_ARE_SMOOTH_ON_THEIR_COMMON_OPEN_BOX_R2
import TOD6_OTHER_END_ACTUAL_BOTH_ACTUAL_SPATIAL_NULL_AXES_HAVE_POSITIVE_FIRST_DERIVATIVE_OF_THE_SAME_CORNER_GAP_AT_THE_ORIGINAL_INTERSECTION_AND_A_COMMON_SMOOTH_FIELD_GERM_R3
import TOD6_OTHER_END_ACTUAL_THE_TWO_REAL_OUTWARD_NULL_SHEET_FIELDS_AT_A_SELECTED_PHYSICAL_CORNER_GENERATE_TWO_SMOOTH_FAMILIES_FROM_THE_SAME_LIP_WHOSE_POSITIVE_TIMES_ENTER_THE_TRUE_POSITIVE_GAP_R5
import TOD6_OTHER_END_ACTUAL_THE_SAME_STRICTLY_TRANSVERSE_PHYSICAL_HEIGHT_FLOW_HAS_A_UNIQUE_SMOOTH_FIRST_HIT_ON_THE_REAL_ZERO_SURFACE_AND_ITS_ENTIRE_RETURN_SEGMENT_STAYS_ON_THE_CHOSEN_CLOSED_SIDE_R2
import TOD6_OTHER_END_ACTUAL_NEAR_EACH_SELECTED_ORIGINAL_DOUBLE_HORIZON_CORNER_THE_ZERO_SET_OF_THE_REAL_CONTINUED_GAP_IS_EXACTLY_THE_SAME_ACTUAL_SPATIAL_LIP_WITH_ITS_OWN_TWO_DIMENSIONAL_LABEL_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.both_true_outward_sheet_flows_have_a_common_open_room_of_smooth_actual_return_times_and_original_lip_labels_and_strictly_order_the_true_gap_along_every_clock
    [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))):
    let V:=OriginalCornerTransversePlane D.axis
    let A:=D.nativeSpatialNullAxis D.upperSpatialContinuation
    let B:=fun x=> -D.nativeSpatialNullAxis D.lowerSpatialContinuation x
    ∀X∈({A,B}:Set (SpaceModel→SpaceModel)),∃d>0,∃(P:SpaceModel×ℝ→SpaceModel)(T:SpaceModel→ℝ)(π:SpaceModel→V),
      T 0=0 ∧ (∀ᶠ x in 𝓝 (0:SpaceModel), ContDiffAt ℝ ∞ T x ∧ ContDiffAt ℝ ∞ π x) ∧
      (∀ᶠ y in 𝓝 (0:V),π (D.spatialActualLip y)=y) ∧
      (∀ᶠ x in 𝓝 (0:SpaceModel),P (x,T x)=D.spatialActualLip (π x) ∧
        (∀s∈Ioo (-d) d,D.actualContinuationGap (P (x,s))=0 ↔ s=T x) ∧
        (0≤D.actualContinuationGap x→T x≤0 ∧ ∀s∈Icc (T x) 0,0≤D.actualContinuationGap (P (x,s)))) ∧
      (∀x∈ball (0:SpaceModel) d,P (x,0)=x ∧ (∀s∈Ioo (-d) d,ContDiffAt ℝ ∞ P (x,s) ∧ HasDerivAt (fun t:ℝ=>P (x,t)) (X (P (x,s))) s) ∧ StrictMonoOn (fun s:ℝ=>D.actualContinuationGap (P (x,s))) (Ioo (-d) d)):=by
  intro V A B X hx
  let q:=D.actualContinuationGap
  let R:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  obtain ⟨q0,qc,der⟩:=D.both_original_outward_sheet_fields_own_a_strict_nonzero_first_derivative_of_the_same_corner_gap_and_are_smooth_on_one_true_spatial_germ future
  obtain ⟨d,dp,P,box⟩:=D.the_same_original_corner_lip_has_both_outward_native_null_flows_with_true_positive_gap_increase_and_no_second_lip_crossing_on_one_uniform_time_box future X hx
  have mybox(a:SpaceModel)(ha:a∈ball 0 d):P (a,0)=a ∧
      (∀s∈Ioo (-d) d,ContDiffAt ℝ ∞ P (a,s) ∧ HasDerivAt (fun t:ℝ=>P (a,t)) (X (P (a,s))) s) ∧
      StrictMonoOn (fun s:ℝ=>q (P (a,s))) (Ioo (-d) d):=⟨(box a ha).1,(box a ha).2.1,(box a ha).2.2.1⟩
  obtain ⟨T,t0,tc,sc,eqn,info⟩:=a_smooth_outward_corner_flow_with_one_strict_signed_gap_has_a_unique_smooth_return_clock_and_actual_footpoint_and_its_segment_from_each_nearby_positive_side_event_stays_nonnegative q P X 0 d dp q0 qc (der X hx).1 mybox
  let s:=fun x:SpaceModel=>P (x,T x)
  let π:=fun x:SpaceModel=>(R.symm (s x)).1
  have s0:s 0=0:=by change P (0,T 0)=0;rw [t0];exact (box 0 (mem_ball_self dp)).1
  have st:Tendsto s (𝓝 0) (𝓝 0):=by
    have a:Tendsto s (𝓝 (0:SpaceModel)) (𝓝 (s 0)):=sc.continuousAt.tendsto
    rwa [s0] at a
  have pc:ContDiffAt ℝ ∞ π 0:=(R.symm.contDiff.contDiffAt.comp 0 sc).fst
  have exactLip:=D.the_zero_set_of_its_actual_continued_gap_near_the_selected_corner_is_exactly_its_original_spatial_lip_with_the_very_same_transverse_label
  have re:∀ᶠ x in 𝓝 (0:SpaceModel),s x=D.spatialActualLip (π x):=by
    filter_upwards [st.eventually exactLip,info] with x l g
    exact l.mp g.1
  have lc:ContinuousAt D.spatialActualLip (0:V):=D.same_box_lip_actual_spatial_time_and_side_near_center.self_of_nhds.1.continuousAt
  have lt:Tendsto D.spatialActualLip (𝓝 (0:V)) (𝓝 (0:SpaceModel)):=D.spatialActualLip_zero ▸ lc.tendsto
  have it:(0:ℝ)∈Ioo (-d) d:=⟨neg_lt_zero.mpr dp,dp⟩
  have names(y:V):(R.symm (D.spatialActualLip y)).1=y:=by
    have eq:R (y,D.lip (y:SpaceModel))=D.spatialActualLip y:=by
      change (y:SpaceModel)+D.lip (y:SpaceModel) • D.axis=D.lip (y:SpaceModel) • D.axis+(y:SpaceModel);abel
    exact (congrArg (fun a:SpaceModel=>(R.symm a).1) eq).symm.trans (congrArg Prod.fst (R.symm_apply_apply _))
  have self:∀ᶠ y in 𝓝 (0:V),π (D.spatialActualLip y)=y:=by
    filter_upwards [lt.eventually info,lt.eventually (ball_mem_nhds (0:SpaceModel) dp),D.physical_time_lip_eventually_reads_both_original_continuations] with y get here equal
    let x:=D.spatialActualLip y
    have zero:q x=0:=by change D.upperSpatialContinuation (D.spatialActualLip y)-D.lowerSpatialContinuation (D.spatialActualLip y)=0;rw [←equal.1,←equal.2,sub_self]
    have start:P (x,0)=x:=(box x here).1
    have hit:q (P (x,0))=0:=(congrArg q start).trans zero
    have ti:T x=0:=((get.2.1 0 it).mp hit).symm
    change (R.symm (P (x,T x))).1=y
    rw [ti,start];exact names y
  let F:=fun b:SpaceModel×ℝ=>q (P b)
  have v0:(0:SpaceModel)∈ball 0 d:=mem_ball_self dp
  have pz:P (0,0)=0:=(box 0 v0).1
  have psm:ContDiffAt ℝ ∞ P ((0:SpaceModel),(0:ℝ)):=((mybox 0 v0).2.1 0 it).1
  have pt:Tendsto P (𝓝 ((0:SpaceModel),(0:ℝ))) (𝓝 (0:SpaceModel)):=by simpa only [pz] using psm.continuousAt.tendsto
  have qsm:∀ᶠ x in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ q x:=by
    filter_upwards [D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ] with x v
    exact ((v D.upperSpatialContinuation (by simp)).1).sub ((v D.lowerSpatialContinuation (by simp)).1)
  have pfull:∀ᶠ b in 𝓝 ((0:SpaceModel),(0:ℝ)),ContDiffAt ℝ ∞ P b:=by
    filter_upwards [(continuous_fst.tendsto ((0:SpaceModel),(0:ℝ))).eventually (ball_mem_nhds 0 dp),(continuous_snd.tendsto ((0:SpaceModel),(0:ℝ))).eventually (isOpen_Ioo.mem_nhds it)] with b h t
    exact ((mybox b.1 h).2.1 b.2 t).1
  have fsm:∀ᶠ b in 𝓝 ((0:SpaceModel),(0:ℝ)),ContDiffAt ℝ ∞ F b:=by
    filter_upwards [pfull,pt.eventually qsm] with b pf qf;exact qf.comp b pf
  let ins:=fun t:ℝ=>((0:SpaceModel),t)
  have ins':HasDerivAt ins ((0,1):SpaceModel×ℝ) 0:=(hasDerivAt_const (0:ℝ) (0:SpaceModel)).prodMk (hasDerivAt_id 0)
  have j:HasDerivAt (F ∘ ins) (fderiv ℝ F ((0:SpaceModel),(0:ℝ)) (0,1)) 0:=(fsm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ins'
  have qf:ContDiffAt ℝ ∞ q (P (0,0)):=by rw [pz];exact qc
  have v:HasDerivAt (F ∘ ins) (fderiv ℝ q (P (0,0)) (X (P (0,0)))) 0:=(qf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ((mybox 0 v0).2.1 0 it).2
  have row:fderiv ℝ F ((0:SpaceModel),(0:ℝ)) (0,1)=fderiv ℝ q 0 (X 0):=by simpa only [pz] using j.unique v
  have fullT:∀ᶠ x in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ T x:=by
    apply one_uninterrupted_real_first_hit_function_for_an_actual_smooth_equation_with_nonzero_clock_row_is_genuinely_smooth_on_a_single_fixed_neighborhood_and_not_only_to_each_order_at_its_center (0:SpaceModel) T F (tc.of_le (by simp))
    · simpa only [t0] using fsm
    · simpa only [t0] using (row.trans_gt (der X hx).1).ne'
    · simpa only [t0] using eqn
  have gt:Tendsto (fun x:SpaceModel=>(x,T x)) (𝓝 0) (𝓝 ((0:SpaceModel),(0:ℝ))):=by
    simpa only [id_eq,t0] using (continuousAt_id.prodMk tc.continuousAt).tendsto
  refine ⟨d,dp,P,T,π,t0,?_,self,?_,mybox⟩
  · filter_upwards [fullT,gt.eventually pfull] with x t pf
    have ss:ContDiffAt ℝ ∞ s x:=pf.comp x (contDiffAt_id.prodMk t)
    exact ⟨t,(R.symm.contDiff.contDiffAt.comp x ss).fst⟩
  · filter_upwards [re,info] with x r v';exact ⟨r,v'.2.1,v'.2.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.both_true_outward_sheet_flows_have_a_common_open_room_of_smooth_actual_return_times_and_original_lip_labels_and_strictly_order_the_true_gap_along_every_clock
