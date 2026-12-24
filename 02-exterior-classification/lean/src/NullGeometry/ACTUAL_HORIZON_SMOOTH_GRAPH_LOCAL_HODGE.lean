import TOD6_HORIZON_LOCAL_CHART_ORIENTATION_R2
import TOD6_ACTUAL_HORIZON_SMOOTH_GRAPH_DUAL_R2

open Set Filter Function Matrix
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_null_graph_local_Hodge_pullback_zero
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (b : SpaceModel → ℝ) (x : SpaceModel) (hb : DifferentiableAt ℝ b x) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let k := chartGradient G (horizonActualGraphDefining b)
    let o := horizon_local_chart_orientation p
    z₀+L (X x) ∈ (extChartAt STModel p).target →
    chartB G (X x) (k (X x)) (k (X x)) = 0 →
    (fun i => k (X x) i) ⬝ᵥ (Matrix.of (ricci G (X x)) *ᵥ fun j => k (X x) j) = 0 →
    ∀ a : SpaceModel, chartB (coordTensor (actualOrientedDual o H.g H.F) p) (z₀+L (X x))
      (L (k (X x))) (L (fderiv ℝ X x a)) = 0 := by
  dsimp only
  intro hz
  exact H.actual_null_graph_dual_pullback_zero (horizon_local_chart_orientation p) p z₀ L b x hb
    hz ((extChartAt STModel p).map_target hz)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_null_graph_local_Hodge_pullback_zero
