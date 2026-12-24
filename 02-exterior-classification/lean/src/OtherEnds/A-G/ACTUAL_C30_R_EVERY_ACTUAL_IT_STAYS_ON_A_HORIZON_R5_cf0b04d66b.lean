import TOD6_OTHER_END_ACTUAL_C30R_IN_THE_TRUE_POSITIVE_SPATIAL_WEDGE_EVERY_EVENT_ABOVE_OR_BELOW_THE_ACTUAL_MIDPOINT_INHERITS_THE_CORRESPONDING_ORIGINAL_END_CHRONOLOGY_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_TWO_FULL_HEIGHT_JETS_FORCE_ANY_TRUE_DIFFERENTIABLE_CURVE_WITH_THE_OUTGOING_TANGENT_TO_ENTER_BOTH_THE_POSITIVE_GAP_AND_ITS_OWN_STRICT_HALF_RELATIVE_TO_THE_MIDPOINT_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_TWO_OUTGOING_NULL_VELOCITIES_AT_A_TRUE_SELECTED_CORNER_OWN_OPPOSITE_MIDPOINT_DERIVATIVES_ON_THE_VERY_SAME_PHYSICAL_CHART_R2
import GEODESIC_ACTUAL_LIFTED_ENDPOINT_JET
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.every_true_spacetime_curve_with_the_outgoing_upper_or_lower_corner_jet_is_immediately_visible_from_the_original_end_in_the_correct_direction_even_without_any_sheet_invariance
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}(D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))(up:Bool)(c:ℝ→M)(c0:c 0=p)(d:MDifferentiableAt RModel STModel c 0):
    let e:=extChartAt STModel p;let z:=e p;let u:=D.upperSpatialContinuation;let l:=D.lowerSpatialContinuation
    let k:= -chartGradient (coordTensor H.g p) (originalCornerAmbientConormal D.frame (fderiv ℝ u 0)) z
    let n:= -chartGradient (coordTensor H.g p) (originalCornerAmbientConormal D.frame (fderiv ℝ l 0)) z
    chartForward p (c 0) (velocity c 0)=(if up then k else -n)→
      ∀ᶠ r:ℝ in 𝓝[>] 0,c r∈(if up then chronoFuture H.g H.timeDirection H.saturatedEnd else chronoPast H.g H.timeDirection H.saturatedEnd):=by
  intro e z u l k n v
  let K:=if up then k else -n
  let w:=fun s:ℝ=>D.frame.symm (e (c s)-z)
  let x:=fun s:ℝ=>(w s).2
  let t:=fun s:ℝ=>(w s).1
  let Z:=D.frame.symm K
  have w0:w 0=0:=by simp only [w,c0,z,sub_self,map_zero]
  have x0:x 0=0:=congrArg Prod.snd w0
  have t0:t 0=0:=congrArg Prod.fst w0
  have mem:c 0∈e.source:=c0.symm ▸ mem_extChartAt_source (I:=STModel) p
  have derivative:HasDerivAt (e∘c) K 0:=by
    have dz:HasDerivAt (e∘c) (chartForward p (c 0) (velocity c 0)) 0:=(chronologyActualForwardChartJet c p 0 d mem).1
    exact dz.congr_deriv v
  have dw:HasDerivAt w Z 0:=D.frame.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (derivative.sub_const z)
  have dx:HasDerivAt x Z.2 0:=(ContinuousLinearMap.snd ℝ ℝ SpaceModel).hasFDerivAt.comp_hasDerivAt 0 dw
  have dt:HasDerivAt t Z.1 0:=(ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt.comp_hasDerivAt 0 dw
  have native:=D.the_actual_written_outgoing_axis_has_strictly_positive_gap_speed_and_the_exact_upper_or_lower_native_graph_speed future up
  have smooth:=D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ.self_of_nhds
  have du:DifferentiableAt ℝ u 0:=(smooth u (by simp [u])).1.differentiableAt (by simp)
  have dl:DifferentiableAt ℝ l 0:=(smooth l (by simp [l])).1.differentiableAt (by simp)
  have point:=D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have zt:D.timeActualLip 0=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
  have uz:u 0=0:=by simpa only [D.spatialActualLip_zero,zt,u] using point.1.symm
  have lz:l 0=0:=by simpa only [D.spatialActualLip_zero,zt,l] using point.2.symm
  have sides:=two_smooth_graph_heights_with_strict_first_order_gap_separate_each_outgoing_tangent_curve_from_the_true_midpoint_on_its_own_full_right_germ u l x t Z.2 Z.1 up uz lz x0 t0 du dl dx dt native.2 native.1
  have source:∀ᶠ s:ℝ in 𝓝 0,c s∈e.source:=d.continuousAt.tendsto.eventually ((isOpen_extChartAt_source (I:=STModel) p).mem_nhds mem)
  have xt:Tendsto x (𝓝 0) (𝓝 0):=x0 ▸ dx.continuousAt.tendsto
  have tt:Tendsto t (𝓝 0) (𝓝 0):=by have h:=dt.continuousAt.tendsto; rw [t0] at h; exact h
  have box:=tt.eventually (isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-D.d) D.d from ⟨neg_lt_zero.mpr D.d_pos,D.d_pos⟩))
  have window:=xt.eventually D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner
  filter_upwards [sides,source.filter_mono nhdsWithin_le_nhds,box.filter_mono nhdsWithin_le_nhds,window.filter_mono nhdsWithin_le_nhds] with s h sc st hx
  have gap:0<D.actualContinuationGap (x s):=h.1
  have a:=D.in_the_strict_genuine_spatial_gap_the_original_midpoint_and_true_vertical_timelike_segment_give_visibility_for_any_time_above_or_below_not_just_for_the_equations_of_the_two_sheets (x s) (t s) (hx.mp gap) gap st
  have write:z+D.frame (t s,x s)=e (c s):=by
    change z+D.frame (D.frame.symm (e (c s)-z))=e (c s)
    rw [D.frame.apply_symm_apply];abel
  have back:e.symm (z+D.frame (t s,x s))=c s:=by rw [write,e.left_inv sc]
  cases b:up
  · have h':t s<(u (x s)+l (x s))/2:=by simpa only [b,Bool.false_eq_true,ite_false] using h.2
    simpa only [Bool.false_eq_true,ite_false] using (back ▸ a.2 h')
  · have h':(u (x s)+l (x s))/2<t s:=by simpa only [b,ite_true] using h.2
    simpa only [ite_true] using (back ▸ a.1 h')
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.every_true_spacetime_curve_with_the_outgoing_upper_or_lower_corner_jet_is_immediately_visible_from_the_original_end_in_the_correct_direction_even_without_any_sheet_invariance
