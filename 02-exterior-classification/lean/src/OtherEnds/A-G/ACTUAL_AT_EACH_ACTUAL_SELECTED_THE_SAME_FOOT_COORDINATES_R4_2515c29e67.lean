import TOD6_OTHER_END_ACTUAL_THE_FOOT_CLOCK_AND_THE_GENUINE_CORNER_ANGLE_OF_BOTH_SELECTED_SHEETS_ARE_JOINTLY_SMOOTH_THROUGHOUT_ONE_REAL_OPEN_NEIGHBORHOOD_WITH_THE_SAME_STRICTLY_ORDERED_PHYSICAL_FLOW_R2
import TOD6_OTHER_END_ACTUAL_ON_EACH_REAL_SELECTED_CORNER_SHEET_THE_WHOLE_RETURN_SEGMENT_FROM_EVERY_NEARBY_POSITIVE_START_ENTERS_ITS_ACTUAL_OPEN_ORDINARY_SPATIAL_ROOM_UNTIL_THE_SAME_UNIQUE_LIP_FOOTPOINT_R3
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_FIRST_RETURN_CLOCK_AND_ORIGINAL_LIP_LABEL_ARE_THE_TWO_SIDED_LOCAL_INVERSE_OF_THE_OUTGOING_FLOW_FROM_THE_LIP_IN_THE_SAME_VISIBLE_SHEET_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.each_of_the_two_original_spatial_generator_flow_charts_is_smoothly_invertible_on_open_germs_with_its_true_positive_half_exactly_the_physical_spatial_gate_of_the_same_selected_wedge
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))):
    let V:=OriginalCornerTransversePlane D.axis
    let A:=D.nativeSpatialNullAxis D.upperSpatialContinuation
    let B:=fun x:SpaceModel=> -D.nativeSpatialNullAxis D.lowerSpatialContinuation x
    ∀X∈({A,B}:Set (SpaceModel→SpaceModel)),∃(P:SpaceModel×ℝ→SpaceModel)(T:SpaceModel→ℝ)(π:SpaceModel→V),
      let J:=fun a:V×ℝ=>P (D.spatialActualLip a.1,a.2)
      let R:=fun x:SpaceModel=>(π x,-T x)
      J 0=0 ∧ R 0=0 ∧ (∀ᶠ a in 𝓝 (0:V×ℝ),ContDiffAt ℝ ∞ J a) ∧ (∀ᶠ x in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ R x) ∧
      (∀ᶠ x in 𝓝 (0:SpaceModel),J (R x)=x) ∧ (∀ᶠ a in 𝓝 (0:V×ℝ),R (J a)=a) ∧
      (∀ᶠ a in 𝓝 (0:V×ℝ),HasDerivAt (fun s:ℝ=>J (a.1,s)) (X (J a)) a.2) ∧
      (∀ᶠ a in 𝓝 (0:V×ℝ),a.2=0→J a=D.spatialActualLip a.1) ∧
      ∀ᶠ a in 𝓝 (0:V×ℝ),(J a∈D.physicalSpatialJetWindow ↔ 0<a.2) ∧ (0<D.actualContinuationGap (J a) ↔ 0<a.2):=by
  intro V A B X hx
  let L:=D.spatialActualLip
  let q:=D.actualContinuationGap
  obtain ⟨d,dp,P,T,π,t0,tr,self,ret,flow⟩:=D.both_true_outward_sheet_flows_have_a_common_open_room_of_smooth_actual_return_times_and_original_lip_labels_and_strictly_order_the_true_gap_along_every_clock future X hx
  obtain ⟨tc,pc⟩:=tr.self_of_nhds
  let F:=fun a:V×ℝ=>(L a.1,a.2)
  let J:=P ∘ F
  let R:=fun x:SpaceModel=>(π x,-T x)
  let A₀:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  have li:Function.Injective L:=by
    have left(y:V):(A₀.symm (L y)).1=y:=by
      have lift:A₀ (y,D.lip (y:SpaceModel))=L y:=by
        change (y:SpaceModel)+D.lip (y:SpaceModel) • D.axis=D.lip (y:SpaceModel) • D.axis+(y:SpaceModel);abel
      rw [←lift,A₀.symm_apply_apply]
    intro x y e
    exact (left x).symm.trans ((congrArg (fun z:SpaceModel=>(A₀.symm z).1) e).trans (left y))
  have smL:ContDiffAt ℝ ∞ L (0:V):=D.same_box_lip_actual_spatial_time_and_side_near_center.self_of_nhds.1
  have l0:L 0=0:=D.spatialActualLip_zero
  have pi0:π 0=0:=by simpa only [D.spatialActualLip_zero] using self.self_of_nhds
  have vt:(0:ℝ)∈Ioo (-d) d:=⟨neg_lt_zero.mpr dp,dp⟩
  have d0:(0:SpaceModel)∈ball (0:SpaceModel) d:=mem_ball_self dp
  have sp:ContDiffAt ℝ ∞ P ((0:SpaceModel),(0:ℝ)):=((flow 0 d0).2.1 0 vt).1
  have dyn(x:SpaceModel)(b:x∈ball 0 d):P (x,0)=x ∧ ∀s∈Ioo (-d) d,HasDerivAt (fun t:ℝ=>P (x,t)) (X (P (x,s))) s:=
    ⟨(flow x b).1,fun s h=>((flow x b).2.1 s h).2⟩
  have sx:=((D.both_original_outward_sheet_fields_own_a_strict_nonzero_first_derivative_of_the_same_corner_gap_and_are_smooth_on_one_true_spatial_germ future).2.2 X hx).2
  obtain ⟨r,rp,rd,restart⟩:=a_true_smooth_autonomous_field_with_a_joint_local_flow_owns_its_composition_law_in_one_common_three_variable_box_without_an_extra_completeness_or_global_flow_assumption X P 0 d dp (sx.mono (fun _ g=>g.of_le (by simp))) sp.continuousAt dyn
  have lip:∀ᶠ y in 𝓝 (0:V),q (L y)=0:=by
    filter_upwards [D.physical_time_lip_eventually_reads_both_original_continuations] with y eq
    change D.upperSpatialContinuation (D.spatialActualLip y)-D.lowerSpatialContinuation (D.spatialActualLip y)=0
    rw [←eq.1,←eq.2,sub_self]
  have hit:=ret.mono (fun _ g=>And.intro g.1 g.2.1)
  obtain ⟨inv,rev⟩:=a_transverse_first_return_of_the_real_local_flow_and_its_genuine_lip_label_invert_the_outgoing_lip_flow_in_both_directions_on_original_neighborhoods (0:SpaceModel) (0:V) q P T π L r rp d rd smL.continuousAt l0 li tc.continuousAt t0 sp.continuousAt (fun x b=>(dyn x b).1) restart hit lip
  have f0:F 0=((0:SpaceModel),(0:ℝ)):=Prod.ext l0 rfl
  have fc:ContDiffAt ℝ ∞ F 0:=(smL.comp (0:V×ℝ) contDiffAt_fst).prodMk contDiffAt_snd
  have j0:J 0=0:=(congrArg P f0).trans ((dyn 0 d0).1)
  have cP:ContDiffAt ℝ ∞ P (F 0):=f0.symm ▸ sp
  have r0:R 0=0:=Prod.ext pi0 (by change -T 0=0;rw [t0,neg_zero])
  have lt:Tendsto L (𝓝 (0:V)) (𝓝 (0:SpaceModel)):=l0 ▸ smL.continuousAt.tendsto
  have lwin:=((lt.comp (continuous_fst.tendsto (0:V×ℝ))).eventually (ball_mem_nhds 0 dp))
  have tw:∀ᶠ a in 𝓝 (0:V×ℝ),a.2∈Ioo (-d) d:=(continuous_snd.tendsto (0:V×ℝ)).eventually (isOpen_Ioo.mem_nhds vt)
  have ls:∀ᶠ y in 𝓝 (0:V),ContDiffAt ℝ ∞ L y:=D.same_box_lip_actual_spatial_time_and_side_near_center.mono (fun _ v=>v.1)
  have js:∀ᶠ a in 𝓝 (0:V×ℝ),ContDiffAt ℝ ∞ J a:=by
    filter_upwards [lwin,tw,(continuous_fst.tendsto (0:V×ℝ)).eventually ls] with a la ta lsm
    exact (((flow (L a.1) la).2.1 a.2 ta).1).comp a ((lsm.comp a contDiffAt_fst).prodMk contDiffAt_snd)
  have jt:Tendsto J (𝓝 (0:V×ℝ)) (𝓝 (0:SpaceModel)):=by simpa only [j0] using js.self_of_nhds.continuousAt.tendsto
  refine ⟨P,T,π,j0,r0,js,tr.mono (fun _ v=>v.2.prodMk v.1.neg),inv,?_,?_,?_,?_⟩
  · filter_upwards [rev] with a h
    refine Prod.ext h.2 ?_
    change -T (P (L a.1,a.2))=a.2
    rw [h.1,neg_neg]
  · filter_upwards [lwin,tw] with a la ta
    exact (dyn (L a.1) la).2 a.2 ta
  · filter_upwards [lwin] with a la
    intro zero
    change P (L a.1,a.2)=L a.1
    rw [zero];exact (dyn (L a.1) la).1
  · filter_upwards [lwin,tw,(continuous_fst.tendsto (0:V×ℝ)).eventually lip,jt.eventually D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner] with a la ta zero gate
    have value:q (P (L a.1,0))=0:=(congrArg q (flow (L a.1) la).1).trans zero
    have way:(0<q (J a) ↔ 0<a.2):=by
      change 0<q (P (L a.1,a.2)) ↔ 0<a.2
      have ord:=((flow (L a.1) la).2.2).lt_iff_lt vt ta
      change q (P (L a.1,0))<q (P (L a.1,a.2)) ↔ (0:ℝ)<a.2 at ord
      rw [value] at ord;exact ord
    exact ⟨gate.symm.trans way,way⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.each_of_the_two_original_spatial_generator_flow_charts_is_smoothly_invertible_on_open_germs_with_its_true_positive_half_exactly_the_physical_spatial_gate_of_the_same_selected_wedge
