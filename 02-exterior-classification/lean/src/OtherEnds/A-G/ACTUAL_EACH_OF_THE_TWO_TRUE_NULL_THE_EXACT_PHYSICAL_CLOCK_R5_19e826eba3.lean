import TOD6_OTHER_END_ACTUAL_AT_EACH_ACTUAL_SELECTED_CORNER_BOTH_SIGNED_SHEET_FLOW_BOXES_ARE_SMOOTH_LOCAL_DIFFEO_GERMS_AND_THE_POSITIVE_TIME_HALF_IS_EXACTLY_THE_GENUINE_PHYSICAL_WINDOW_UNDER_THE_SAME_FOOT_COORDINATES_R4
import TOD6_OTHER_END_ACTUAL_EACH_ORIGINAL_OUTWARD_SHEET_HAS_A_SINGLE_GENUINE_SMOOTH_FLOW_FROM_THE_TRUE_TWO_DIMENSIONAL_CORNER_LIP_WHOSE_POSITIVE_TIMES_LIE_IN_THE_SELECTED_REAL_SPATIAL_WINDOW_R2
import TOD6_OTHER_END_ACTUAL_AT_THE_SHARED_REAL_CORNER_ITSELF_BOTH_ORIGINAL_SHEET_PARAMETRIZATIONS_READ_THE_TRUE_NULL_VELOCITY_OF_THEIR_SPATIAL_AXES_IN_THE_SAME_AMBIENT_SPACETIME_CHART
import TOD6_OTHER_END_ACTUAL_STRICTLY_INSIDE_THE_SELECTED_CORNER_GAP_THE_REAL_UPPER_FACE_IS_IN_THE_CHRONOLOGICALLY_VISIBLE_FUTURE_HORIZON_AND_THE_REAL_LOWER_FACE_IS_IN_THE_VISIBLE_PAST_HORIZON_R2
import TOD6_OTHER_END_ACTUAL_THE_TRUE_SPATIAL_GENERATOR_TRAJECTORY_ON_EITHER_ORIGINAL_POSITIVE_CORNER_FACE_READS_BACK_INTO_THE_ACTUAL_SPACETIME_AS_A_NONNULL_NULL_CURVE_WITH_THE_RIGHT_PHYSICAL_VELOCITY_R5
import TOD6_OTHER_END_ACTUAL_A_REAL_NATIVE_NONNULL_NULL_CURVE_IN_ONE_TRUE_SPACETIME_CHART_HAS_THE_ORIGINAL_PHYSICAL_VELOCITY_AND_THE_SAME_NULL_METRIC_AFTER_ITS_ACTUAL_INVERSE_CHART
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_ORIGINAL_SPATIAL_CORNER_SURFACE_HAS_A_SINGLE_INTRINSIC_SMOOTH_PHYSICAL_METRIC_ON_THE_REAL_TWO_DIMENSIONAL_LIP_IN_ITS_OWN_NATIVE_LABELS_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.each_of_the_two_true_null_faces_of_this_selected_corner_owns_one_joint_actual_physical_flow_and_one_reading_map_recovering_both_original_angle_and_genuine_clock_from_each_nearby_spacetime_event
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (upper:Bool):
    let V:=OriginalCornerTransversePlane D.axis
    let e:=extChartAt STModel p
    let z:=e p
    let h:=if upper then D.upperSpatialContinuation else D.lowerSpatialContinuation
    let a:ℝ:=if upper then 1 else -1
    let face:=if upper then H.Hplus else H.Hminus
    let read:=fun w:SpaceTimeModel=>(D.frame.symm (w-z)).2
    ∃(J:V×ℝ→SpaceTimeModel)(R:SpaceModel→V×ℝ),R 0=0 ∧ (∀b:V×ℝ,J b=D.nativeCornerSheetEvent h (read (J b))) ∧
      (∀ᶠ u in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ R u ∧ read (J (R u))=u) ∧
      (∀ᶠ b in 𝓝 (0:V×ℝ),R (read (J b))=b ∧ (read (J b)∈D.physicalSpatialJetWindow ↔ 0<b.2)) ∧ J 0=z ∧ fderiv ℝ J 0 (0,1)=a • D.nativeCornerSheetNullAxis h 0 ∧
      (∀ᶠ b in 𝓝 (0:V),J (b,0)=z+D.frame (D.timeActualLip b,D.spatialActualLip b) ∧ e.symm (J (b,0))=D.actualAngularLipImmersion b) ∧
      ∀ᶠ b in 𝓝 (0:V×ℝ),ContDiffAt ℝ ∞ J b ∧ J b∈e.target ∧
        ContMDiffAt 𝓘(ℝ,V×ℝ) STModel ∞ (e.symm ∘ J) b ∧
        (0<b.2→let c:=fun t:ℝ=>e.symm (J (b.1,t))
          c b.2∈face ∧ MDifferentiableAt RModel STModel c b.2 ∧ velocity c b.2≠0 ∧ H.g (c b.2) (velocity c b.2) (velocity c b.2)=0):=by
  intro V e z h a face read
  let E:=D.nativeCornerSheetEvent h
  let K:=D.nativeCornerSheetNullAxis h
  let X:=fun x:SpaceModel=>a • D.nativeSpatialNullAxis h x
  have sel:h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)):=by cases upper <;> simp [h]
  have az:a≠0:=by cases upper <;> simp [a]
  have hx:X∈({D.nativeSpatialNullAxis D.upperSpatialContinuation,fun x:SpaceModel=> -D.nativeSpatialNullAxis D.lowerSpatialContinuation x}:Set (SpaceModel→SpaceModel)):=by
    cases upper <;> simp [X,h,a]
  obtain ⟨P,T,π,q0,r0,qs,rs,inv,rev,der,ini,gate⟩:=D.each_of_the_two_original_spatial_generator_flow_charts_is_smoothly_invertible_on_open_germs_with_its_true_positive_half_exactly_the_physical_spatial_gate_of_the_same_selected_wedge future X hx
  let Q:=fun b:V×ℝ=>P (D.spatialActualLip b.1,b.2)
  have qz:Q 0=0:=q0
  let R:=fun u:SpaceModel=>(π u,-T u)
  have iT:Tendsto (fun b:V=>(b,(0:ℝ))) (𝓝 (0:V)) (𝓝 (0:V×ℝ)):=(continuous_id.prodMk continuous_const).tendsto (0:V)
  have initial:∀ᶠ b in 𝓝 (0:V),Q (b,0)=D.spatialActualLip b:=(iT.eventually ini).mono (fun b eq=>eq rfl)
  have flow:∀ᶠ b in 𝓝 (0:V×ℝ),ContDiffAt ℝ ∞ Q b ∧ HasDerivAt (fun s:ℝ=>Q (b.1,s)) (X (Q b)) b.2 ∧
      (0<b.2→0<D.actualContinuationGap (Q b) ∧ Q b∈D.physicalSpatialJetWindow):=by
    filter_upwards [qs,der,gate] with b m d g
    exact ⟨m,d,fun pos=>⟨g.2.mpr pos,g.1.mpr pos⟩⟩
  have ht:∀ᶠ x in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ h x:=D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ.mono (fun _ g=>(g h sel).1)
  have eps(x:SpaceModel)(hh:ContDiffAt ℝ ∞ h x):ContDiffAt ℝ ∞ E x:=by
    change ContDiffAt ℝ ∞ (fun y:SpaceModel=>z+D.frame (h y,y)) x
    exact contDiffAt_const.add (D.frame.contDiff.contDiffAt.comp x (hh.prodMk contDiffAt_id))
  let J:=E ∘ Q
  obtain ⟨base,_,_,_,native⟩:=D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there h sel
  have j0:J 0=z:=(congrArg E q0).trans base
  have q0s:ContDiffAt ℝ ∞ Q 0:=flow.self_of_nhds.1
  have qt:Tendsto Q (𝓝 (0:V×ℝ)) (𝓝 (0:SpaceModel)):=by simpa only [qz] using q0s.continuousAt.tendsto
  have smooth:∀ᶠ b in 𝓝 (0:V×ℝ),ContDiffAt ℝ ∞ J b:=by
    filter_upwards [flow,qt.eventually ht] with b f h₀
    exact (eps _ h₀).comp b f.1
  have jt:Tendsto J (𝓝 (0:V×ℝ)) (𝓝 z):=by simpa only [j0] using smooth.self_of_nhds.continuousAt.tendsto
  have target:z∈e.target:=e.map_source (mem_extChartAt_source p)
  have qj:HasDerivAt (fun t:ℝ=>Q ((0:V),t)) (a • D.nativeSpatialNullAxis h 0) 0:=by
    have get:=flow.self_of_nhds.2.1
    change HasDerivAt (fun t:ℝ=>Q ((0:V),t)) (a • D.nativeSpatialNullAxis h (Q 0)) 0 at get
    rw [qz] at get;exact get
  have en:ContDiffAt ℝ ∞ E (Q 0):=by rw [qz];exact eps 0 ht.self_of_nhds
  have col:HasDerivAt (fun t:ℝ=>J ((0:V),t)) (a • K 0) 0:=by
    have o:=en.differentiableAt (by simp)
    have l:=o.hasFDerivAt.comp_hasDerivAt 0 qj
    change HasDerivAt (fun t:ℝ=>J ((0:V),t)) (fderiv ℝ E (Q 0) (a • D.nativeSpatialNullAxis h 0)) 0 at l
    have nat:fderiv ℝ E 0 (D.nativeSpatialNullAxis h 0)=K 0:=native
    rw [qz,map_smul,nat] at l;exact l
  have insert:HasDerivAt (fun t:ℝ=>((0:V),t)) (0,1) 0:=(hasDerivAt_const (0:ℝ) (0:V)).prodMk (hasDerivAt_id (0:ℝ))
  have jet:HasDerivAt (fun t:ℝ=>J ((0:V),t)) (fderiv ℝ J 0 (0,1)) 0:=(smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 insert
  have readE(u:SpaceModel):read (E u)=u:=by
    change (D.frame.symm ((z+D.frame (h u,u))-z)).2=u
    rw [add_sub_cancel_left,D.frame.symm_apply_apply]
  have nativeRep(b:V×ℝ):J b=E (read (J b)):=by
    change E (Q b)=E (read (E (Q b)))
    rw [readE]
  refine ⟨J,R,r0,nativeRep,?_,?_,j0,jet.unique col,?_,?_⟩
  · filter_upwards [rs,inv] with u m r
    exact ⟨m,(readE (Q (R u))).trans r⟩
  · filter_upwards [rev,gate] with b r g
    change R (read (E (Q b)))=b ∧ (read (E (Q b))∈D.physicalSpatialJetWindow ↔ 0<b.2)
    rw [readE]
    exact ⟨r,g.1⟩
  · filter_upwards [initial,D.physical_time_lip_eventually_reads_both_original_continuations] with b value eq
    have written:J (b,0)=z+D.frame (D.timeActualLip b,D.spatialActualLip b):=by
      change z+D.frame (h (Q (b,0)),Q (b,0))=z+D.frame (D.timeActualLip b,D.spatialActualLip b)
      rw [value]
      cases upper
      · rw [show h=D.lowerSpatialContinuation from rfl,←eq.2]
      · rw [show h=D.upperSpatialContinuation from rfl,←eq.1]
    exact ⟨written,congrArg e.symm written⟩
  · filter_upwards [smooth,jt.eventually ((isOpen_extChartAt_target p).mem_nhds target),flow] with b sm bT fo
    have inv:ContMDiffAt STModel STModel ∞ e.symm (J b):=(contMDiffOn_extChartAt_symm (x:=p)).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds bT)
    refine ⟨sm,bT,inv.comp b (contMDiffAt_iff_contDiffAt.mpr sm),?_⟩
    intro bt
    obtain ⟨gap,win⟩:=fo.2.2 bt
    obtain ⟨tg,nz,nn,axis⟩:=D.an_actual_outward_spatial_sheet_trajectory_has_exactly_its_own_physical_nonzero_null_velocity_at_every_real_selected_positive_side_instant h sel (fun t:ℝ=>Q (b.1,t)) b.2 a az win fo.2.1
    obtain ⟨md,_,non,nul⟩:=H.a_true_nonzero_written_null_curve_in_a_genuine_spacetime_chart_reads_back_as_a_physical_null_curve_with_its_exact_original_manifold_velocity p (fun t:ℝ=>J (b.1,t)) b.2 _ tg axis nz nn
    have actual:=D.the_actual_midpoint_and_two_true_vertical_timelike_pieces_place_the_two_real_open_sheet_points_in_the_genuine_visible_ordinary_future_and_past_horizons (Q b) win gap
    refine ⟨?_,md,non,nul⟩
    cases upper
    · exact actual.2
    · exact actual.1
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.each_of_the_two_true_null_faces_of_this_selected_corner_owns_one_joint_actual_physical_flow_and_one_reading_map_recovering_both_original_angle_and_genuine_clock_from_each_nearby_spacetime_event
