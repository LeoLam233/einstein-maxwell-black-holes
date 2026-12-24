import TOD6_OTHER_END_ACTUAL_BOTH_ENDPOINTS_OF_EACH_TRUE_VERTICAL_PHYSICAL_WEDGE_ARE_IN_THE_SAME_SIDE_CLOSURE
import TOD6_OTHER_END_ACTUAL_EVERY_POINT_OF_THE_TRUE_COMMON_ANGULAR_LIP_IS_AN_ACTUAL_DOUBLE_HORIZON_EVENT_IN_THE_CLOSURE_OF_THIS_SPECIFIC_SELECTED_OPEN_SIDE_AND_THE_NATIVE_ANGULAR_READER_IS_ITS_LEFT_INVERSE_R4
import TOD6_OTHER_END_ACTUAL_STRICTLY_INSIDE_THE_SELECTED_CORNER_GAP_THE_REAL_UPPER_FACE_IS_IN_THE_CHRONOLOGICALLY_VISIBLE_FUTURE_HORIZON_AND_THE_REAL_LOWER_FACE_IS_IN_THE_VISIBLE_PAST_HORIZON_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.both_continued_physical_faces_over_every_nearby_positive_spatial_gap_own_the_actual_same_selected_side_label_through_its_own_closure
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p) (side:Set M)
    (sr:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2):
    let e:=extChartAt STModel p
    ∀ᶠ y in 𝓝 (0:SpaceModel),0<D.actualContinuationGap y→
      let a:=e.symm (D.nativeCornerSheetEvent D.upperSpatialContinuation y)
      let b:=e.symm (D.nativeCornerSheetEvent D.lowerSpatialContinuation y)
      a∈closure side ∧ b∈closure side ∧ a∈H.Hplus ∧ b∈H.Hminus:=by
  intro e
  let z:=e p
  let h:=D.upperSpatialContinuation
  let g:=D.lowerSpatialContinuation
  let W:=fun v:SpaceModel×ℝ=>z+D.frame (v.2,v.1)
  let F:=e.symm ∘ W
  have w0:W 0=z:=by change z+D.frame (0,0)=z;rw [←Prod.zero_eq_mk,map_zero,add_zero]
  have wc:Continuous W:=continuous_const.add (D.frame.continuous.comp (continuous_snd.prodMk continuous_fst))
  have wt:Tendsto W (𝓝 (0:SpaceModel×ℝ)) (𝓝 z):=by simpa only [w0] using wc.tendsto (0:SpaceModel×ℝ)
  have tg:z∈e.target:=e.map_source (mem_extChartAt_source p)
  have ip:e.symm z=p:=e.left_inv (mem_extChartAt_source p)
  have tF:Tendsto F (𝓝 (0:SpaceModel×ℝ)) (𝓝 p):=by
    have ic:ContinuousAt e.symm z:=(continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds tg)
    simpa only [F,ip] using ic.tendsto.comp wt
  have room:∀ᶠ a in 𝓝 (0:SpaceModel×ℝ),ContinuousAt F a ∧ (g a.1<a.2→a.2<h a.1→F a∈side):=by
    filter_upwards [tF.eventually sr,wt.eventually ((isOpen_extChartAt_target p).mem_nhds tg)] with a eq ok
    have sc:ContinuousAt e.symm (W a):=(continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds ok)
    refine ⟨sc.comp wc.continuousAt,?_⟩
    intro l u
    have rd:D.frame.symm (e (F a)-z)=(a.2,a.1):=by
      change D.frame.symm (e (e.symm (W a))-z)=(a.2,a.1)
      rw [e.right_inv ok];change D.frame.symm ((z+D.frame (a.2,a.1))-z)=_
      rw [add_sub_cancel_left,D.frame.symm_apply_apply]
    apply eq.mpr
    change g (D.frame.symm (e (F a)-z)).2<(D.frame.symm (e (F a)-z)).1 ∧ (D.frame.symm (e (F a)-z)).1<h (D.frame.symm (e (F a)-z)).2
    rw [rd];exact ⟨l,u⟩
  have reg:=D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ.self_of_nhds
  have gR:ContinuousAt g 0:=(reg D.lowerSpatialContinuation (by simp)).1.continuousAt
  have hR:ContinuousAt h 0:=(reg D.upperSpatialContinuation (by simp)).1.continuousAt
  have zero:=D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have ht0:D.timeActualLip 0=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
  have gz:g 0=0:=by simpa only [g,D.spatialActualLip_zero,ht0] using zero.2.symm
  have hz:h 0=0:=by simpa only [h,D.spatialActualLip_zero,ht0] using zero.1.symm
  have edge:=both_ends_of_each_strict_vertical_interval_in_an_actual_open_side_lie_in_the_closure_of_that_very_side_on_a_single_neighborhood_even_when_the_interval_collapses_at_the_central_corner (0:SpaceModel) 0 F g h side gz hz gR hR room
  filter_upwards [edge,D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner] with y ep gate
  intro positive
  obtain ⟨bottom,top⟩:=ep (sub_pos.mp positive)
  have o:=D.the_actual_midpoint_and_two_true_vertical_timelike_pieces_place_the_two_real_open_sheet_points_in_the_genuine_visible_ordinary_future_and_past_horizons y (gate.mp positive) positive
  exact ⟨top,bottom,o.1,o.2⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.both_continued_physical_faces_over_every_nearby_positive_spatial_gap_own_the_actual_same_selected_side_label_through_its_own_closure
