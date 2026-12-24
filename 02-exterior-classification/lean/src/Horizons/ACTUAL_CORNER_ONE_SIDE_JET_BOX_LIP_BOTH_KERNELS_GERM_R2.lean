import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_ACTUAL_SHEET_TG_GERM
import TOD6_HORIZON_ACTUAL_CORNER_COMPOSED_LIP_SECOND_IN_SHEET_KERNEL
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

theorem same_box_actual_lip_second_both_kernel_germs
    (D : H.OriginalOneSideCornerJetBox p) :
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    let X := fun y : OriginalCornerTransversePlane D.axis =>
      z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),
      ∀ u v : OriginalCornerTransversePlane D.axis,
        originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y))
          (immersionSecond G X y u v) = 0 ∧
        originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y))
          (immersionSecond G X y u v) = 0 := by
  dsimp only
  let V := OriginalCornerTransversePlane D.axis
  let z := extChartAt STModel p p
  let G := coordTensor H.g p
  let X := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
  filter_upwards [D.same_box_lip_actual_spatial_time_and_side_near_center,
    D.same_box_both_graph_continuations_smooth_on_actual_lip_germ,
    D.same_box_both_lip_generation_germs_at_nearby_points,
    D.same_box_two_extended_height_residuals_zero_on_actual_lip_germ] with y hS hC hE hT
  intro u v
  have h (c : SpaceModel → ℝ) (hc : ContDiffAt ℝ ∞ c (D.spatialActualLip y))
      (he : D.timeActualLip =ᶠ[𝓝 y] c ∘ D.spatialActualLip)
      (hm : c ∈ ({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel → ℝ))) :
      originalCornerAmbientConormal D.frame (fderiv ℝ c (D.spatialActualLip y))
        (immersionSecond G X y u v) = 0 := by
    have hEq : X =ᶠ[𝓝 y] (fun x => z+D.frame (c x,x)) ∘ D.spatialActualLip := by
      filter_upwards [he] with q hq
      change z+D.frame (D.timeActualLip q,D.spatialActualLip q) =
        z+D.frame (c (D.spatialActualLip q),D.spatialActualLip q)
      rw [hq]; rfl
    exact original_corner_composed_lip_second_vector_in_same_sheet_kernel G D.frame z c
      D.spatialActualLip X y u v hc hS.1 hEq (hT c hm)
  exact ⟨h _ hC.1 hE.1 (by simp),h _ hC.2 hE.2 (by simp)⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_actual_lip_second_both_kernel_germs
