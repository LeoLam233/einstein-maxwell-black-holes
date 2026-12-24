import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_TG_ON_SIDE_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_TRACE_GERMS_R6
import TOD6_HORIZON_ACTUAL_CORNER_SAME_EXTENDED_GRAPH_TG_AT_LIP_R4

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

theorem same_box_actual_two_extended_sheets_second_tangent_at_lip_center
    (D : H.OriginalOneSideCornerJetBox p) :
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    ∀ c ∈ ({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel → ℝ)),
      ∀ u v : SpaceModel, originalCornerAmbientConormal D.frame (fderiv ℝ c 0)
        (immersionSecond G (fun y => z+D.frame (c y,y)) 0 u v) = 0 := by
  dsimp only
  let W := D.physicalSpatialJetWindow
  let R := originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  let z := extChartAt STModel p p
  let G := coordTensor H.g p
  have hT := D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have hTime0 : D.timeActualLip 0 = 0 := by change D.bPlus (D.spatialActualLip 0) = 0; rw [D.spatialActualLip_zero,D.hp0]
  rw [hTime0,D.spatialActualLip_zero] at hT
  have hΓ (c : SpaceModel → ℝ) (hc0 : c 0 = 0) :
      ContinuousAt (chartGamma G) (z+D.frame (c 0,(0:SpaceModel))) := by
    rw [hc0,←Prod.zero_eq_mk,map_zero,add_zero]
    have hz : z ∈ (extChartAt STModel p).target :=
      (extChartAt STModel p).map_source (mem_extChartAt_source p)
    exact (((actualChartGamma_smooth H.g H.g_smooth H.lorentz p) z hz).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).continuousAt
  have hP : EqOn D.upperSpatialContinuation D.bPlus W := by
    intro y hy
    change (D.jp (R y)).1 = D.bPlus y
    rw [(D.physical_spatial_jet_window_matches_both_original_jets y hy).1.2]
    exact congrArg D.bPlus (original_corner_vertical_true_right_inverse_reads_same_spatial D.axis D.unit_axis y)
  have hQ : EqOn D.lowerSpatialContinuation D.bMinus W := by
    intro y hy
    change (D.jq (R y)).1 = D.bMinus y
    rw [(D.physical_spatial_jet_window_matches_both_original_jets y hy).2.2]
    exact congrArg D.bMinus (original_corner_vertical_true_right_inverse_reads_same_spatial D.axis D.unit_axis y)
  have hJ := D.same_box_center_continuations_have_original_first_jet
  intro c hc
  rcases (show c = D.upperSpatialContinuation ∨ c = D.lowerSpatialContinuation from by
    simpa only [mem_insert_iff,mem_singleton_iff] using hc) with h|h
  · rw [h]
    exact original_corner_same_extended_actual_graph_second_tangent_at_lip G D.frame z D.bPlus _
      W D.physical_spatial_jet_window_actual_open hP 0 D.zero_mem_closure_physical_spatial_jet_window
      hJ.1.1 (hΓ _ hT.1.symm)
      (fun y hy => (D.physical_spatial_jet_window_matches_both_original_jets y hy).1.1)
      (fun y hy => (D.same_box_original_heights_are_totally_geodesic_on_actual_side y hy).1)
  · rw [h]
    exact original_corner_same_extended_actual_graph_second_tangent_at_lip G D.frame z D.bMinus _
      W D.physical_spatial_jet_window_actual_open hQ 0 D.zero_mem_closure_physical_spatial_jet_window
      hJ.2.1 (hΓ _ hT.2.symm)
      (fun y hy => (D.physical_spatial_jet_window_matches_both_original_jets y hy).2.1)
      (fun y hy => (D.same_box_original_heights_are_totally_geodesic_on_actual_side y hy).2)

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_actual_two_extended_sheets_second_tangent_at_lip_center
