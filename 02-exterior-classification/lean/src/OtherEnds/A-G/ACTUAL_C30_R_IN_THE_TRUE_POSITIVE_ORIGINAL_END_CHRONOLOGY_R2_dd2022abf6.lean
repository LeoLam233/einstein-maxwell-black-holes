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

theorem ClassificationInput.OriginalOneSideCornerJetBox.in_the_strict_genuine_spatial_gap_the_original_midpoint_and_true_vertical_timelike_segment_give_visibility_for_any_time_above_or_below_not_just_for_the_equations_of_the_two_sheets
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}(D:H.OriginalOneSideCornerJetBox p)
    (x:SpaceModel)(t:ℝ)(win:x∈D.physicalSpatialJetWindow)(gap:0<D.actualContinuationGap x)
    (box:t∈Ioo (-D.d) D.d):
    let e:=extChartAt STModel p;let Q:=e.symm (e p+D.frame (t,x));let mid:=(D.upperSpatialContinuation x+D.lowerSpatialContinuation x)/2
    (mid<t→Q∈chronoFuture H.g H.timeDirection H.saturatedEnd) ∧ (t<mid→Q∈chronoPast H.g H.timeDirection H.saturatedEnd):=by
  intro e Q mid
  let line:=fun s:ℝ=>e.symm (e p+D.frame (s,x))
  obtain ⟨up,lo,inR,_,_,_,_⟩:=D.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points x win
  have ord:D.bMinus x<D.bPlus x:=by
    change 0<D.upperSpatialContinuation x-D.lowerSpatialContinuation x at gap
    rw [up.self_of_nhds,lo.self_of_nhds] at gap;exact sub_pos.mp gap
  have mm:mid=(D.bMinus x+D.bPlus x)/2:=by dsimp [mid];rw [up.self_of_nhds,lo.self_of_nhds,add_comm]
  have midB:(mid,x)∈Ioo (-D.d) D.d ×ˢ ball (0:SpaceModel) D.R:=by rw [mm];exact (D.heights x inR).2.2
  have inner:line mid∈H.outside:=(D.actual (mid,x) midB).1.mpr ⟨by rw [mm];linarith,by rw [mm];linarith⟩
  have point:(t,x)∈Ioo (-D.d) D.d ×ˢ ball (0:SpaceModel) D.R:=⟨box,inR⟩
  constructor
  · intro lt
    obtain ⟨w,wE,before⟩:=inner.2
    have after:Chronological H.g H.timeDirection (line mid) Q:=Relation.TransGen.single (D.vertical mid t x midB point lt)
    exact ⟨w,wE,before.trans after⟩
  · intro lt
    obtain ⟨w,wE,after⟩:=inner.1
    have before:Chronological H.g H.timeDirection Q (line mid):=Relation.TransGen.single (D.vertical t mid x point midB lt)
    exact ⟨w,wE,before.trans after⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.in_the_strict_genuine_spatial_gap_the_original_midpoint_and_true_vertical_timelike_segment_give_visibility_for_any_time_above_or_below_not_just_for_the_equations_of_the_two_sheets
