import TOD6_HORIZON_ACTUAL_GENERIC_COMPACT_CONVEX_C2_LIPSCHITZ
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

/-- The Christoffel term in the original physical chart is bounded
and Lipschitz on one common compact convex chart ball. The bound is
on the full bilinear operator used in both original height Hessians. -/
theorem ClassificationInput.original_wedge_true_chart_christoffel_uniform_local
    {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
    [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) {z : SpaceTimeModel}
    (hz : z ∈ (extChartAt STModel p).target) :
    ∃ r > (0:ℝ), ∃ C : NNReal,
      closedBall z r ⊆ (extChartAt STModel p).target ∧
      (∀ y ∈ closedBall z r, ‖chartGamma (coordTensor H.g p) y‖ ≤ C) ∧
      LipschitzOnWith C (chartGamma (coordTensor H.g p)) (closedBall z r) := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp ((isOpen_extChartAt_target p).mem_nhds hz)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  let B := closedBall z r
  have hB : B ⊆ (extChartAt STModel p).target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hBall
  let Γ : SpaceTimeModel → ConnectionSlot := chartGamma (coordTensor H.g p)
  have hS (y : SpaceTimeModel) (hy : y ∈ B) : ContDiffAt ℝ ∞ Γ y :=
    (actualChartGamma_smooth H.g H.g_smooth H.lorentz p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hB hy))
  have hS₂ (y : SpaceTimeModel) (hy : y ∈ B) : ContDiffAt ℝ (1+1) Γ y :=
    (hS y hy).of_le (by simp)
  obtain ⟨C,hBound,hLip⟩ := horizon_local_compact_convex_C2_bound_lipschitz Γ B
    (isCompact_closedBall z r) (convex_closedBall z r) hS₂
  exact ⟨r,hr,C,hB,hBound,hLip⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_wedge_true_chart_christoffel_uniform_local
