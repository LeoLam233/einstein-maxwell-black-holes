import TOD6_OTHER_END_ACTUAL_NEAR_A_SELECTED_ORIGINAL_CORNER_THE_POSITIVE_CONTINUED_GAP_IS_EXACTLY_THE_ORIGINAL_OPEN_SIDE_JET_WINDOW_IN_THE_SAME_PHYSICAL_SPATIAL_COORDINATES_R2
import TOD6_OTHER_END_ACTUAL_STRICTLY_INSIDE_THE_SELECTED_CORNER_GAP_THE_REAL_UPPER_FACE_IS_IN_THE_CHRONOLOGICALLY_VISIBLE_FUTURE_HORIZON_AND_THE_REAL_LOWER_FACE_IS_IN_THE_VISIBLE_PAST_HORIZON_R2
import TOD6_OTHER_END_ACTUAL_EITHER_ORDINARY_TIME_SIDE_HAS_NONNEGATIVE_ORIGINAL_STATIONARY_SQUARE_AT_THE_TRUE_POINT
import TOD6_HORIZON_GENERATOR_ACTUAL_CONTINUOUS_STATIONARY_BARRIER_R3
import TOD6_OTHER_END_ACTUAL_BOTH_ACTUAL_SPATIAL_NULL_AXES_HAVE_POSITIVE_FIRST_DERIVATIVE_OF_THE_SAME_CORNER_GAP_AT_THE_ORIGINAL_INTERSECTION_AND_A_COMMON_SMOOTH_FIELD_GERM_R3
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_center_of_every_original_corner_room_is_in_the_closure_of_each_true_ordinary_horizon_and_its_original_stationary_square_is_nonnegative_without_selecting_a_second_corner_room
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p):
    p∈closure H.Hplus ∧ p∈closure H.Hminus ∧ 0≤H.g p (H.T p) (H.T p):=by
  let _ : MeasurableSpace M:=borel M
  let _ : BorelSpace M:=⟨rfl⟩
  let e:=extChartAt STModel p
  let z:=e p
  let win:=D.physicalSpatialJetWindow
  have :NeBot (𝓝[win] (0:SpaceModel)):=mem_closure_iff_nhdsWithin_neBot.mp D.zero_mem_closure_physical_spatial_jet_window
  have pairs:∀ᶠ x in 𝓝[win] (0:SpaceModel),
      e.symm (D.nativeCornerSheetEvent D.upperSpatialContinuation x)∈H.Hplus ∧
      e.symm (D.nativeCornerSheetEvent D.lowerSpatialContinuation x)∈H.Hminus:=by
    filter_upwards [self_mem_nhdsWithin,D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner.filter_mono (nhdsWithin_le_nhds (s:=win))] with x xw sign
    exact D.the_actual_midpoint_and_two_true_vertical_timelike_pieces_place_the_two_real_open_sheet_points_in_the_genuine_visible_ordinary_future_and_past_horizons x xw (sign.mpr xw)
  have point:=D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have tt:D.timeActualLip 0=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
  have u0:D.upperSpatialContinuation 0=0:=by simpa only [D.spatialActualLip_zero,tt] using point.1.symm
  have l0:D.lowerSpatialContinuation 0=0:=by simpa only [D.spatialActualLip_zero,tt] using point.2.symm
  have ep:p∈e.source:=mem_extChartAt_source p
  have read (h:SpaceModel→ℝ) (h0:h 0=0) (hc:ContinuousAt h 0):
      Tendsto (fun x=>e.symm (D.nativeCornerSheetEvent h x)) (𝓝[win] (0:SpaceModel)) (𝓝 p):=by
    have n0:D.nativeCornerSheetEvent h 0=z:=by change z+D.frame (h 0,0)=z;rw [h0,←Prod.zero_eq_mk,map_zero,add_zero]
    have nc:ContinuousAt (D.nativeCornerSheetEvent h) 0:=continuousAt_const.add (D.frame.continuous.continuousAt.comp (hc.prodMk continuousAt_id))
    have r0:e.symm z=p:=e.left_inv ep
    have es:ContinuousAt e.symm z:=(continuousOn_extChartAt_symm (I:=STModel) p).continuousAt ((isOpen_extChartAt_target (I:=STModel) p).mem_nhds (e.map_source ep))
    have n:Tendsto (D.nativeCornerSheetEvent h) (𝓝[win] (0:SpaceModel)) (𝓝 z):=by simpa only [n0] using nc.tendsto.mono_left (nhdsWithin_le_nhds (s:=win))
    simpa only [Function.comp_def,r0] using es.tendsto.comp n
  obtain ⟨⟨u,_⟩,⟨l,_⟩⟩:=D.same_box_center_continuations_have_original_first_jet
  have plus:p∈closure H.Hplus:=mem_closure_of_tendsto (read _ u0 u.continuousAt) (pairs.mono fun _ h=>h.1)
  have minus:p∈closure H.Hminus:=mem_closure_of_tendsto (read _ l0 l.continuousAt) (pairs.mono fun _ h=>h.2)
  refine ⟨plus,minus,?_⟩
  have keep:H.Hplus⊆{x:M|0≤H.g x (H.T x) (H.T x)}:=fun x hx=>H.other_end_actual_either_ordinary_original_horizon_has_nonnegative_same_stationary_square x (Or.inl hx)
  exact (closure_minimal keep (isClosed_le continuous_const H.actual_stationary_square_continuous)) plus
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_center_of_every_original_corner_room_is_in_the_closure_of_each_true_ordinary_horizon_and_its_original_stationary_square_is_nonnegative_without_selecting_a_second_corner_room
