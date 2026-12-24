import TOD6_OTHER_END_ACTUAL_A_UNIQUE_SIGNED_RETURN_OF_AN_OUTGOING_NULL_AXIS_STAYS_IN_EVERY_FIXED_TRUE_NEIGHBORHOOD_OF_THE_CORNER_AND_IN_THE_STRICT_POSITIVE_SIDE_AT_EVERY_TIME_AFTER_ITS_FOOTPOINT_R2
import TOD6_OTHER_END_ACTUAL_NEAR_A_SELECTED_ORIGINAL_CORNER_THE_POSITIVE_CONTINUED_GAP_IS_EXACTLY_THE_ORIGINAL_OPEN_SIDE_JET_WINDOW_IN_THE_SAME_PHYSICAL_SPATIAL_COORDINATES_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.both_actual_selected_sheet_fields_have_a_unique_smooth_labelled_foot_and_every_nearby_positive_side_point_is_joined_to_that_same_foot_by_its_actual_flow_entirely_in_the_original_positive_spatial_room
    [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))):
    let V:=OriginalCornerTransversePlane D.axis
    let A:=D.nativeSpatialNullAxis D.upperSpatialContinuation
    let B:=fun x=> -D.nativeSpatialNullAxis D.lowerSpatialContinuation x
    ∀X∈({A,B}:Set (SpaceModel→SpaceModel)),∃d>0,∃(P:SpaceModel×ℝ→SpaceModel)(T:SpaceModel→ℝ)(π:SpaceModel→V),
      T 0=0 ∧ ContDiffAt ℝ ∞ T 0 ∧ ContDiffAt ℝ ∞ π 0 ∧
      (∀ᶠ y in 𝓝 (0:V),π (D.spatialActualLip y)=y) ∧
      (∀ᶠ x in 𝓝 (0:SpaceModel),P (x,T x)=D.spatialActualLip (π x) ∧
        (∀s∈Ioo (-d) d,D.actualContinuationGap (P (x,s))=0 ↔ s=T x) ∧
        (0≤D.actualContinuationGap x→T x≤0 ∧ ∀s∈Icc (T x) 0,0≤D.actualContinuationGap (P (x,s)))) ∧
      (∀x∈ball (0:SpaceModel) d,P (x,0)=x ∧ ∀s∈Ioo (-d) d,ContDiffAt ℝ ∞ P (x,s) ∧ HasDerivAt (fun t:ℝ=>P (x,t)) (X (P (x,s))) s) ∧
      ∀ᶠ x in 𝓝 (0:SpaceModel),0<D.actualContinuationGap x→
        T x∈Ioo (-d) 0 ∧ ∀s∈Ioc (T x) 0,0<D.actualContinuationGap (P (x,s)) ∧ P (x,s)∈D.physicalSpatialJetWindow:=by
  intro V A B X hx
  let q:=D.actualContinuationGap
  let R:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  obtain ⟨q0,qc,der⟩:=D.both_original_outward_sheet_fields_own_a_strict_nonzero_first_derivative_of_the_same_corner_gap_and_are_smooth_on_one_true_spatial_germ future
  obtain ⟨d,dp,P,box⟩:=D.the_same_original_corner_lip_has_both_outward_native_null_flows_with_true_positive_gap_increase_and_no_second_lip_crossing_on_one_uniform_time_box future X hx
  have mybox(a:SpaceModel)(ha:a∈ball 0 d):P (a,0)=a ∧
      (∀s∈Ioo (-d) d,ContDiffAt ℝ ∞ P (a,s) ∧ HasDerivAt (fun t:ℝ=>P (a,t)) (X (P (a,s))) s) ∧
      StrictMonoOn (fun s:ℝ=>q (P (a,s))) (Ioo (-d) d):=⟨(box a ha).1,(box a ha).2.1,(box a ha).2.2.1⟩
  obtain ⟨T,t0,tc,sc,_,info⟩:=a_smooth_outward_corner_flow_with_one_strict_signed_gap_has_a_unique_smooth_return_clock_and_actual_footpoint_and_its_segment_from_each_nearby_positive_side_event_stays_nonnegative q P X 0 d dp q0 qc (der X hx).1 mybox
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
  let U:Set SpaceModel:={x|0<q x ↔ x∈D.physicalSpatialJetWindow}
  have ug:U∈𝓝 (0:SpaceModel):=D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner
  have d0: (0:SpaceModel)∈ball (0:SpaceModel) d:=mem_ball_self dp
  have native:∀ᶠ x in 𝓝 (0:SpaceModel),P (x,0)=x ∧ q (P (x,T x))=0 ∧ StrictMonoOn (fun s:ℝ=>q (P (x,s))) (Ioo (-d) d):=by
    filter_upwards [ball_mem_nhds (0:SpaceModel) dp,info] with x h i
    exact ⟨(mybox x h).1,i.1,(mybox x h).2.2⟩
  have half:=a_positive_start_for_an_actual_outgoing_flow_reaches_its_zero_foot_in_strict_negative_time_and_stays_inside_every_given_physical_gate_with_strict_gap_everywhere_after_its_foot (0:SpaceModel) q P T U ug (mybox 0 d0).1 t0 ((mybox 0 d0).2.1 0 it).1.continuousAt tc.continuousAt d dp native
  have tt:Tendsto T (𝓝 0) (𝓝 (0:ℝ)):=t0 ▸ tc.continuousAt.tendsto
  refine ⟨d,dp,P,T,π,t0,tc,pc,self,?_,?_,?_⟩
  · filter_upwards [re,info] with x r v;exact ⟨r,v.2.1,v.2.2⟩
  · intro x h;exact ⟨(mybox x h).1,(mybox x h).2.1⟩
  · filter_upwards [half,tt.eventually (isOpen_Ioo.mem_nhds it)] with x g tx
    intro pos
    obtain ⟨nt,near,strict⟩:=g pos
    refine ⟨⟨tx.1,nt⟩,?_⟩
    intro s hs
    have portion:P (x,s)∈U:=near s ⟨hs.1.le,hs.2⟩
    exact ⟨strict s hs,portion.mp (strict s hs)⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.both_actual_selected_sheet_fields_have_a_unique_smooth_labelled_foot_and_every_nearby_positive_side_point_is_joined_to_that_same_foot_by_its_actual_flow_entirely_in_the_original_positive_spatial_room
