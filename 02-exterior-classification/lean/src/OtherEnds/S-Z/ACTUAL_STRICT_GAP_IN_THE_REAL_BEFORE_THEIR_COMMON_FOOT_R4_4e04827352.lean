import TOD6_OTHER_END_ACTUAL_NEAR_A_SELECTED_ORIGINAL_CORNER_THE_POSITIVE_CONTINUED_GAP_IS_EXACTLY_THE_ORIGINAL_OPEN_SIDE_JET_WINDOW_IN_THE_SAME_PHYSICAL_SPATIAL_COORDINATES_R2
import TOD6_OTHER_END_ACTUAL_INSIDE_THE_TRUE_POSITIVE_SPATIAL_WINDOW_OF_A_SELECTED_CORNER_BOTH_SMOOTH_HEIGHTS_COINCIDE_AS_GERMS_WITH_THEIR_ORIGINAL_HORIZON_FACES_AND_HAVE_THE_VERY_SAME_DERIVATIVES
import TOD6_OTHER_END_ACTUAL_ON_THE_TRUE_ORIGINAL_NULL_GRAPH_THE_SPATIAL_PROJECTION_OF_ITS_RAISED_HEIGHT_GRADIENT_RECONSTRUCTS_THE_WHOLE_NONZERO_AMBIENT_GENERATOR_WITH_ITS_REAL_TANGENCY_R4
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_two_original_height_events_over_the_same_selected_positive_gap_lie_on_the_two_distinct_physical_open_faces_of_the_bare_spacetime
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (x:SpaceModel) (win:x∈D.physicalSpatialJetWindow) (gap:0<D.actualContinuationGap x):
    let e:=extChartAt STModel p
    let a:=e.symm (D.nativeCornerSheetEvent D.upperSpatialContinuation x)
    let b:=e.symm (D.nativeCornerSheetEvent D.lowerSpatialContinuation x)
    a∈H.HplusClosed \ H.HminusClosed ∧ b∈H.HminusClosed \ H.HplusClosed ∧ a≠b:=by
  let e:=extChartAt STModel p
  let z:=e p
  obtain ⟨gu,gd,ball,_,_,up,lo⟩:=D.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points x win
  obtain ⟨pu,pd,_⟩:=D.heights x ball
  have u:D.upperSpatialContinuation x=D.bPlus x:=gu.self_of_nhds
  have v:D.lowerSpatialContinuation x=D.bMinus x:=gd.self_of_nhds
  have ne:D.bPlus x≠D.bMinus x:=by
    change 0<D.upperSpatialContinuation x-D.lowerSpatialContinuation x at gap
    rw [u,v] at gap
    exact (sub_pos.mp gap).ne'
  have f:e.symm (z+D.frame (D.bPlus x,x))∉H.HminusClosed:=fun h=>ne ((D.actual _ pu).2.2.mp h)
  have g:e.symm (z+D.frame (D.bMinus x,x))∉H.HplusClosed:=fun h=>ne ((D.actual _ pd).2.1.mp h).symm
  change e.symm (z+D.frame (D.upperSpatialContinuation x,x))∈_ ∧
    e.symm (z+D.frame (D.lowerSpatialContinuation x,x))∈_ ∧
    e.symm (z+D.frame (D.upperSpatialContinuation x,x))≠e.symm (z+D.frame (D.lowerSpatialContinuation x,x))
  rw [u,v]
  exact ⟨⟨up,f⟩,⟨lo,g⟩,fun eq=>f (eq.symm ▸ lo)⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_two_original_height_events_over_the_same_selected_positive_gap_lie_on_the_two_distinct_physical_open_faces_of_the_bare_spacetime
