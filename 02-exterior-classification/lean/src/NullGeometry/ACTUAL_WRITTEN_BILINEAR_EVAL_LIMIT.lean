import NULL_AREA_ACTUAL_STATIONARY_WAVE

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Alternate implementation of the actual metric limit: it is
enough to take the finite sum of the original coefficients evaluated
on the moving physical state. This avoids an operator-topology
instance for the assembled metric. -/
theorem actualWritten_chartB_eval_tendsto (p : M)
    {z u v : ℕ → SpaceTimeModel} {z₀ u₀ v₀ : SpaceTimeModel}
    (ht : z₀ ∈ (extChartAt STModel p).target)
    (hz : Tendsto z atTop (𝓝 z₀)) (hu : Tendsto u atTop (𝓝 u₀))
    (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => chartB (coordTensor H.g p) (z n) (u n) (v n))
      atTop (𝓝 (chartB (coordTensor H.g p) z₀ u₀ v₀)) := by
  simp only [chartB_eval]
  have hJ := actualMetricJetAt H.g H.g_smooth p z₀ ht
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  have hU : Tendsto (fun n => u n i) atTop (𝓝 (u₀ i)) :=
    (axisRead i).continuous.continuousAt.tendsto.comp hu
  have hV : Tendsto (fun n => v n j) atTop (𝓝 (v₀ j)) :=
    (axisRead j).continuous.continuousAt.tendsto.comp hv
  exact ((hJ i j).continuousAt.tendsto.comp hz).mul (hU.mul hV)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualWritten_chartB_eval_tendsto

