import TOD6_ACTUAL_HORIZON_GEOMETRIC_GRAPH_BOX_R2
import TOD6_HORIZON_APPENDIX_ACTUAL_FLUX_ADAPTER_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem actual_box_appendix_weak (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → H.actualNullAreaDistribution
        (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0) :
    ∃ r > 0, let G := nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
      ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 r →
        (∫ x, ∑ i : Fin 3,horizonAppendixActualFlux G (horizonAppendixActualJet D.b x) i *
          fderiv ℝ ψ x (endUnitAxis i)) = 0 := by
  obtain ⟨r,hr,hweak⟩ := D.homogeneous_weak hZero
  refine ⟨r,hr,?_⟩
  dsimp only
  intro ψ hψ hS
  simp only [horizon_appendix_actual_flux_reads_same,horizon_appendix_axis_same]
  exact hweak ψ hψ hS

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_box_appendix_weak
