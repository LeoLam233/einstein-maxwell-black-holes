import TOD6_HORIZON_ACTUAL_CORNER_NORMALIZED_PHYS_CHART_CONNECTION
import TOD6_AFFINE_WRITTEN_ISOMETRY

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The derivative of the exact rechart used for total geodesicity is
also the isometry of the same physical metric at the chart center. -/
theorem ClassificationInput.actual_corner_normalized_phys_chart_isometry
    (H : ClassificationInput (M:=M) (S:=S)) (p q : M)
    (hq : p ∈ (extChartAt STModel q).source) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) :
    let z := extChartAt STModel p p
    let Z := extChartAt STModel q p
    let R := fun w => L.symm (H.rechart q p w-z)
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    ∀ u v, chartB (coordTensor H.g q) Z u v =
      chartB G 0 (fderiv ℝ R Z u) (fderiv ℝ R Z v) := by
  dsimp only
  let z := extChartAt STModel p p
  let Z := extChartAt STModel q p
  let R₀ := H.rechart q p
  let R := fun w => L.symm (R₀ w-z)
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  have hp : p ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  have hR₀C := H.actual_rechart_smooth_on_original_overlap q p ((extChartAt STModel q).map_source hq)
    (show (extChartAt STModel q).symm Z ∈ (extChartAt STModel p).source by
      rw [(extChartAt STModel q).left_inv hq]; exact hp)
  have hN := H.actual_rechart_overlap_germ_around_original_point q p hq hp
  obtain ⟨hJ,_⟩ := horizon_corner_affine_postcompose_exact_two_jets R₀ Z z L
    (hR₀C.of_le (by simp)) (hN.mono (fun y hy => hy.2.2.differentiableAt (by simp)))
  have hd (w : SpaceTimeModel) :
      L (fderiv ℝ R Z w) = chartForward p p (chartBackward q p w) := by
    rw [hJ]
    have h := H.rechart_deriv hq hp (chartBackward q p w)
    rwa [chartForward_backward q p hq] at h
  intro u v
  change chartB (coordTensor H.g q) Z u v = chartB G 0 (fderiv ℝ R Z u) (fderiv ℝ R Z v)
  rw [nullFluxBoxMetric_bilinear,map_zero,add_zero,hd u,hd v,
    chartB_read_at_source H.g q p hq,chartB_read_at_source H.g p p hp,
    chartBackward_forward p p hp,chartBackward_forward p p hp]

theorem ClassificationInput.actual_corner_normalized_phys_chart_derivative_onto
    (H : ClassificationInput (M:=M) (S:=S)) (p q : M)
    (hq : p ∈ (extChartAt STModel q).source) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) :
    let z := extChartAt STModel p p
    let Z := extChartAt STModel q p
    let R := fun w => L.symm (H.rechart q p w-z)
    Surjective (fderiv ℝ R Z) := by
  dsimp only
  let z := extChartAt STModel p p
  let Z := extChartAt STModel q p
  let R₀ := H.rechart q p
  let R := fun w => L.symm (R₀ w-z)
  have hp : p ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  have hR₀C := H.actual_rechart_smooth_on_original_overlap q p ((extChartAt STModel q).map_source hq)
    (show (extChartAt STModel q).symm Z ∈ (extChartAt STModel p).source by
      rw [(extChartAt STModel q).left_inv hq]; exact hp)
  have hN := H.actual_rechart_overlap_germ_around_original_point q p hq hp
  obtain ⟨hJ,_⟩ := horizon_corner_affine_postcompose_exact_two_jets R₀ Z z L
    (hR₀C.of_le (by simp)) (hN.mono (fun y hy => hy.2.2.differentiableAt (by simp)))
  intro y
  refine ⟨chartForward q p (chartBackward p p (L y)),?_⟩
  apply L.injective
  rw [hJ]
  change fderiv ℝ (H.rechart q p) (extChartAt STModel q p)
    (chartForward q p (chartBackward p p (L y))) = L y
  have h := H.rechart_deriv hq hp (chartBackward p p (L y))
  exact h.trans (chartForward_backward p p hp (L y))


end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_corner_normalized_phys_chart_isometry

#print axioms EMClassification.ClassificationInput.actual_corner_normalized_phys_chart_derivative_onto
