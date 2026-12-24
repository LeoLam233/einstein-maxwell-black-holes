import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_VALUE_TRACE_R3
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_SMOOTH_R2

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

def spatialActualLip (B : H.OriginalOneSideCornerJetBox p) (y : OriginalCornerTransversePlane B.axis) :
    SpaceModel := B.lip (y:SpaceModel) • B.axis + y

def timeActualLip (B : H.OriginalOneSideCornerJetBox p) (y : OriginalCornerTransversePlane B.axis) :
    ℝ := B.bPlus (B.spatialActualLip y)

omit [MeasurableSpace M] [BorelSpace M] in theorem spatialActualLip_zero (B : H.OriginalOneSideCornerJetBox p) : B.spatialActualLip 0 = 0 := by
  simp [spatialActualLip,B.lip0]

omit [MeasurableSpace M] [BorelSpace M] in theorem physical_time_lip_eventually_reads_both_original_continuations
    (B : H.OriginalOneSideCornerJetBox p) :
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane B.axis),
    B.timeActualLip y = B.upperSpatialContinuation (B.spatialActualLip y) ∧
    B.timeActualLip y = B.lowerSpatialContinuation (B.spatialActualLip y) := by
  let V := OriginalCornerTransversePlane B.axis
  let L : V →L[ℝ] SpaceModel := V.subtypeL
  let q := fun y : V => (L y,B.lip (L y))
  have hL : Tendsto L (𝓝 (0:V)) (𝓝 (0:SpaceModel)) := by
    simpa only [map_zero] using (L.continuous.continuousAt : ContinuousAt L (0:V)).tendsto
  have hqC : ContinuousAt q 0 := L.continuous.continuousAt.prodMk
    (B.same_box_lip_and_time_contDiffAt.1.continuousAt.tendsto.comp hL)
  have hq0 : q 0 = (0:OriginalCornerVerticalDomain) := by simp [q,B.lip0]
  have hq : Tendsto q (𝓝 (0:V)) (𝓝 (0:OriginalCornerVerticalDomain)) := by
    simpa only [hq0] using hqC.tendsto
  have hRoom := hq.eventually (B.room_open.mem_nhds B.room0)
  have hBall := hL.eventually (ball_mem_nhds (0:SpaceModel) B.v_pos)
  filter_upwards [hBall,hRoom] with y hy hyR
  have h := B.same_box_continued_height_values_on_lip (L y) hy hyR
  have hr : originalCornerVerticalTrueRightInverse B.axis B.unit_axis (B.spatialActualLip y) =
      (L y,B.lip (L y)) := by
    change originalCornerVerticalTrueRightInverse B.axis B.unit_axis
      (B.lip (y:SpaceModel) • B.axis+(y:SpaceModel)) = ((y:SpaceModel),B.lip (y:SpaceModel))
    rw [add_comm (B.lip (y:SpaceModel) • B.axis) (y:SpaceModel)]
    exact original_corner_vertical_true_right_inverse_at_original_axis_split B.axis B.unit_axis y
      (B.lip (y:SpaceModel))
  change B.bPlus (B.spatialActualLip y) =
      (B.jp (originalCornerVerticalTrueRightInverse B.axis B.unit_axis (B.spatialActualLip y))).1 ∧
    B.bPlus (B.spatialActualLip y) =
      (B.jq (originalCornerVerticalTrueRightInverse B.axis B.unit_axis (B.spatialActualLip y))).1
  rw [hr]
  exact ⟨h.1.symm,h.2.symm⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.spatialActualLip_zero
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.physical_time_lip_eventually_reads_both_original_continuations
