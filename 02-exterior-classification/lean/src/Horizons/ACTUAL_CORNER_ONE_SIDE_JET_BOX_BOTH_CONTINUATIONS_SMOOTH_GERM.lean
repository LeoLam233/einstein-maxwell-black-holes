import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_GERM_SUPPORT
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

omit [MeasurableSpace M] [BorelSpace M] in
theorem same_box_both_graph_continuations_smooth_on_actual_lip_germ
    (D : H.OriginalOneSideCornerJetBox p) :
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),
      ContDiffAt ℝ ∞ D.upperSpatialContinuation (D.spatialActualLip y) ∧
      ContDiffAt ℝ ∞ D.lowerSpatialContinuation (D.spatialActualLip y) := by
  filter_upwards [D.same_box_lip_actual_spatial_time_and_side_near_center] with y h
  let R := originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  let x := D.spatialActualLip y
  have hR : R x = ((y:SpaceModel),D.lip (y:SpaceModel)) := by
    change R (D.lip (y:SpaceModel) • D.axis+(y:SpaceModel)) = ((y:SpaceModel),D.lip (y:SpaceModel))
    rw [add_comm (D.lip (y:SpaceModel) • D.axis) (y:SpaceModel)]
    exact original_corner_vertical_true_right_inverse_at_original_axis_split D.axis D.unit_axis y (D.lip y)
  have hMem : R x ∈ D.room := hR.symm ▸ h.2.2.2
  exact ⟨((D.jp_smooth _ hMem).contDiffAt (D.room_open.mem_nhds hMem)).fst.comp x R.contDiff.contDiffAt,
    ((D.jq_smooth _ hMem).contDiffAt (D.room_open.mem_nhds hMem)).fst.comp x R.contDiff.contDiffAt⟩

omit [MeasurableSpace M] [BorelSpace M] in
theorem same_box_both_lip_generation_germs_at_nearby_points
    (D : H.OriginalOneSideCornerJetBox p) :
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),
      (D.timeActualLip =ᶠ[𝓝 y] D.upperSpatialContinuation ∘ D.spatialActualLip) ∧
      (D.timeActualLip =ᶠ[𝓝 y] D.lowerSpatialContinuation ∘ D.spatialActualLip) := by
  obtain ⟨U,hU,hOp,h0⟩ := _root_.mem_nhds_iff.mp
    D.physical_time_lip_eventually_reads_both_original_continuations
  filter_upwards [hOp.mem_nhds h0] with y hy
  have he := hOp.mem_nhds hy
  exact ⟨Filter.Eventually.mono he (fun _ hu => (hU hu).1),
    Filter.Eventually.mono he (fun _ hu => (hU hu).2)⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_both_graph_continuations_smooth_on_actual_lip_germ
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_both_lip_generation_germs_at_nearby_points
