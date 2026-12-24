import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_BOTH_CONTINUATIONS_SMOOTH_GERM
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_TG_ON_SIDE_R2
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

theorem same_box_two_extended_height_residuals_zero_on_actual_lip_germ
    (D : H.OriginalOneSideCornerJetBox p) :
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),
      ∀ c ∈ ({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel → ℝ)),
        ∀ u v : SpaceModel,
          originalCornerAmbientConormal D.frame (fderiv ℝ c (D.spatialActualLip y))
            (immersionSecond G (fun x => z+D.frame (c x,x)) (D.spatialActualLip y) u v) = 0 := by
  dsimp only
  let V := OriginalCornerTransversePlane D.axis
  let W := D.physicalSpatialJetWindow
  let R := originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  let z := extChartAt STModel p p
  let G := coordTensor H.g p
  let X := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
  have h0T : D.timeActualLip (0:V) = 0 := by
    change D.bPlus (D.spatialActualLip 0) = 0
    rw [D.spatialActualLip_zero,D.hp0]
  have hX0 : X 0 = z := by
    change z+D.frame (D.timeActualLip (0:V),D.spatialActualLip (0:V)) = z
    rw [h0T,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero]
  have hXc : ContinuousAt X 0 := by
    have h₀ := D.same_box_lip_actual_spatial_time_and_side_near_center.self_of_nhds
    exact continuousAt_const.add (D.frame.continuous.continuousAt.tendsto.comp
      (h₀.2.1.continuousAt.prodMk h₀.1.continuousAt).tendsto)
  have hz : z ∈ (extChartAt STModel p).target :=
    (extChartAt STModel p).map_source (mem_extChartAt_source p)
  have hX : ∀ᶠ y in 𝓝 (0:V), X y ∈ (extChartAt STModel p).target := by
    apply hXc.tendsto.eventually
    rw [hX0]
    exact (isOpen_extChartAt_target p).mem_nhds hz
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
  filter_upwards [D.same_box_lip_actual_spatial_time_and_side_near_center,
    D.same_box_both_graph_continuations_smooth_on_actual_lip_germ,
    D.physical_time_lip_eventually_reads_both_original_continuations,hX] with y hS hC hT hy
  have hΓ (c : SpaceModel → ℝ) (he : D.timeActualLip y = c (D.spatialActualLip y)) :
      ContinuousAt (chartGamma G) (z+D.frame (c (D.spatialActualLip y),D.spatialActualLip y)) := by
    rw [←he]
    exact (((actualChartGamma_smooth H.g H.g_smooth H.lorentz p) (X y) hy).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hy)).continuousAt
  intro c hc
  rcases (show c = D.upperSpatialContinuation ∨ c = D.lowerSpatialContinuation from by
    simpa only [mem_insert_iff,mem_singleton_iff] using hc) with he|he
  · rw [he]
    exact original_corner_same_extended_actual_graph_second_tangent_at_lip G D.frame z D.bPlus _
      W D.physical_spatial_jet_window_actual_open hP (D.spatialActualLip y) hS.2.2.1
      hC.1 (hΓ _ hT.1)
      (fun x hx => (D.physical_spatial_jet_window_matches_both_original_jets x hx).1.1)
      (fun x hx => (D.same_box_original_heights_are_totally_geodesic_on_actual_side x hx).1)
  · rw [he]
    exact original_corner_same_extended_actual_graph_second_tangent_at_lip G D.frame z D.bMinus _
      W D.physical_spatial_jet_window_actual_open hQ (D.spatialActualLip y) hS.2.2.1
      hC.2 (hΓ _ hT.2)
      (fun x hx => (D.physical_spatial_jet_window_matches_both_original_jets x hx).2.1)
      (fun x hx => (D.same_box_original_heights_are_totally_geodesic_on_actual_side x hx).2)

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_two_extended_height_residuals_zero_on_actual_lip_germ
