import TOD6_OTHER_END_ACTUAL_NEAR_A_SELECTED_ORIGINAL_CORNER_THE_POSITIVE_CONTINUED_GAP_IS_EXACTLY_THE_ORIGINAL_OPEN_SIDE_JET_WINDOW_IN_THE_SAME_PHYSICAL_SPATIAL_COORDINATES_R2
import TOD6_OTHER_END_ACTUAL_INSIDE_THE_TRUE_POSITIVE_SPATIAL_WINDOW_OF_A_SELECTED_CORNER_BOTH_SMOOTH_HEIGHTS_COINCIDE_AS_GERMS_WITH_THEIR_ORIGINAL_HORIZON_FACES_AND_HAVE_THE_VERY_SAME_DERIVATIVES
import TOD6_OTHER_END_ACTUAL_THE_TWO_ORIGINAL_CONTINUED_CORNER_HEIGHTS_HAVE_SMOOTH_PHYSICAL_SPATIAL_GENERATOR_FIELDS_OF_BOTH_NULL_GRADIENTS_THROUGHOUT_A_SINGLE_OPEN_AMBIENT_ROOM_R3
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_actual_midpoint_and_two_true_vertical_timelike_pieces_place_the_two_real_open_sheet_points_in_the_genuine_visible_ordinary_future_and_past_horizons
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (x:SpaceModel) (win:x∈D.physicalSpatialJetWindow) (gap:0<D.actualContinuationGap x):
    let e:=extChartAt STModel p
    e.symm (D.nativeCornerSheetEvent D.upperSpatialContinuation x)∈H.Hplus ∧
      e.symm (D.nativeCornerSheetEvent D.lowerSpatialContinuation x)∈H.Hminus:=by
  let e:=extChartAt STModel p
  let z:=e p
  let line:=fun s:ℝ=>e.symm (z+D.frame (s,x))
  let t:=(D.bMinus x+D.bPlus x)/2
  obtain ⟨up,lo,ball,_,_,uH,lH⟩:=D.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points x win
  have pos:D.bMinus x<D.bPlus x:=by
    change 0<D.upperSpatialContinuation x-D.lowerSpatialContinuation x at gap
    rw [up.self_of_nhds,lo.self_of_nhds] at gap;exact sub_pos.mp gap
  have lower:D.bMinus x<t:=by dsimp [t];linarith
  have higher:t<D.bPlus x:=by dsimp [t];linarith
  obtain ⟨hi,low,mid⟩:=D.heights x ball
  have inner:line t∈H.outside:=(D.actual (t,x) mid).1.mpr ⟨lower,higher⟩
  have uStep:Chronological H.g H.timeDirection (line t) (line (D.bPlus x)):=Relation.TransGen.single (D.vertical t (D.bPlus x) x mid hi higher)
  have lStep:Chronological H.g H.timeDirection (line (D.bMinus x)) (line t):=Relation.TransGen.single (D.vertical (D.bMinus x) t x low mid lower)
  obtain ⟨end1,m1,ready⟩:=inner.2
  obtain ⟨end2,m2,leaves⟩:=inner.1
  have a:line (D.bPlus x)∈H.Hplus:=⟨uH,⟨end1,m1,ready.trans uStep⟩⟩
  have b:line (D.bMinus x)∈H.Hminus:=⟨lH,⟨end2,m2,lStep.trans leaves⟩⟩
  change line (D.upperSpatialContinuation x)∈H.Hplus ∧ line (D.lowerSpatialContinuation x)∈H.Hminus
  rw [up.self_of_nhds,lo.self_of_nhds];exact ⟨a,b⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_actual_midpoint_and_two_true_vertical_timelike_pieces_place_the_two_real_open_sheet_points_in_the_genuine_visible_ordinary_future_and_past_horizons
