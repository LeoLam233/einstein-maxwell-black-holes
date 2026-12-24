import TOD6_ACTUAL_HORIZON_AFFINE_TEST_LIFT_R2
import NULL_AREA_CHART_TEST_SUPPORT_R3

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The true chart gradient of the physical lift is the chart
gradient of the same model cutoff, extended by zero outside the
chart. Thus the original wave and the model graph test use one φ. -/
theorem horizon_affine_lift_gradient_eq
    (G : Cov2) (p : M) (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (f : SpaceTimeModel → ℝ) (φ : M → ℝ)
    (hSupp : tsupport f ⊆ (fun y => z+L y) ⁻¹' (extChartAt STModel p).target)
    (hRead : ∀ y, z+L y ∈ (extChartAt STModel p).target →
      φ ((extChartAt STModel p).symm (z+L y)) = f y) :
    let X := fun y => (extChartAt STModel p).symm (z+L y)
    let O := (fun y => z+L y) ⁻¹' (extChartAt STModel p).target
    O.indicator (chartGradient G (φ ∘ X)) = chartGradient G f := by
  dsimp only
  classical
  let X := fun y => (extChartAt STModel p).symm (z+L y)
  let O := (fun y => z+L y) ⁻¹' (extChartAt STModel p).target
  have hO : IsOpen O := (isOpen_extChartAt_target p).preimage (continuous_const.add L.continuous)
  funext y
  change O.indicator (chartGradient G (φ ∘ X)) y = chartGradient G f y
  by_cases hy : y ∈ O
  · rw [indicator_of_mem hy]
    have hEq : φ ∘ X =ᶠ[𝓝 y] f := by
      filter_upwards [hO.mem_nhds hy] with u hu
      exact hRead u hu
    unfold chartGradient
    simp only [chartPartial,hEq.fderiv_eq]
  · rw [indicator_of_notMem hy]
    exact (nullArea_chartGradient_zero_of_test_nhds (G:=G)
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hSupp h)))).symm

end
end EMClassification
#print axioms EMClassification.horizon_affine_lift_gradient_eq