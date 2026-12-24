import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_BOTH_KERNELS_GERM_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_GAP_GERM_R2
import TOD6_HORIZON_ACTUAL_CORNER_COMMON_PHYSICAL_KERNEL_FDERIV_RANGE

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

theorem other_end_actual_same_lip_two_kernels_produce_physical_tangent_field (D : H.OriginalOneSideCornerJetBox p)
    (W : SpaceTimeModel → SpaceTimeModel) :
    let z := extChartAt STModel p p
    let X := fun y : OriginalCornerTransversePlane D.axis => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    (∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),
      originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y)) (W (X y)) = 0 ∧
      originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y)) (W (X y)) = 0) →
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis), W (X y) ∈ (fderiv ℝ X y).range := by
  dsimp only
  intro hKernel
  let V := OriginalCornerTransversePlane D.axis
  let A : V →L[ℝ] SpaceModel := V.subtypeL
  let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let a : V → ℝ := D.lip ∘ A
  let t := D.timeActualLip
  let z := extChartAt STModel p p
  let X := fun y : V => z+D.frame (t y,D.spatialActualLip y)
  have hS : D.spatialActualLip = fun y : V => T (y,a y) := by
    funext y
    change D.lip (A y) • D.axis+A y = A y+D.lip (A y) • D.axis
    exact add_comm _ _
  have hX : X = fun y : V => z+D.frame (t y,T (y,a y)) := by unfold X; rw [hS]
  obtain ⟨r,hr,hBa,_⟩ := D.same_box_lip_and_time_on_common_ball
  have hA : Tendsto A (𝓝 (0:V)) (𝓝 (0:SpaceModel)) := by
    simpa only [map_zero] using (A.continuous.continuousAt : ContinuousAt A (0:V)).tendsto
  filter_upwards [hA.eventually (ball_mem_nhds (0:SpaceModel) hr),
    D.same_box_lip_actual_spatial_time_and_side_near_center,
    D.same_box_both_graph_continuations_smooth_on_actual_lip_germ,
    D.same_box_both_lip_generation_germs_at_nearby_points,
    D.same_box_actual_lip_axial_slope_gap_persists,
    hKernel] with y hy hAt hC hE hGap hK
  have ha : DifferentiableAt ℝ a y :=
    (((hBa (A y) hy).contDiffAt (isOpen_ball.mem_nhds hy)).comp y A.contDiff.contDiffAt).differentiableAt (by simp)
  have ht : DifferentiableAt ℝ t y := hAt.2.1.differentiableAt (by simp)
  have hs : HasFDerivAt D.spatialActualLip
      (T.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ V).prod (fderiv ℝ a y))) y := by
    rw [hS]
    exact T.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk ha.hasFDerivAt)
  have hF (b : SpaceModel → ℝ) (hb : ContDiffAt ℝ ∞ b (D.spatialActualLip y))
      (he : t =ᶠ[𝓝 y] b ∘ D.spatialActualLip) :
      ∀ u : V, fderiv ℝ b (D.spatialActualLip y) (T (u,fderiv ℝ a y u)) = fderiv ℝ t y u := by
    have he' := he.fderiv_eq.trans ((hb.differentiableAt (by simp)).hasFDerivAt.comp y hs).fderiv
    intro u
    exact (congrArg (fun f : V →L[ℝ] ℝ => f u) he').symm
  have hT : T (0,1) = D.axis := by change (0:V).val+(1:ℝ) • D.axis = D.axis; simp
  obtain ⟨w,hw⟩ := original_corner_ambient_kernel_common_actual_fderiv_range D.frame T z a t y ha ht
    (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y)) (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y))
    (hF _ hC.1 hE.1) (hF _ hC.2 hE.2) (by rw [hT]; exact hGap.ne.symm)
    (W (X y)) hK.1 hK.2
  exact ⟨w,(congrArg (fun f : V → SpaceTimeModel => fderiv ℝ f y w) hX).trans hw⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.other_end_actual_same_lip_two_kernels_produce_physical_tangent_field
