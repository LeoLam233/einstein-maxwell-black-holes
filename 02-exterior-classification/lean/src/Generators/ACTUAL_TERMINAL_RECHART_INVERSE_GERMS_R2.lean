import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_INVERSE_GERM_LOWER
import RAY_ACTUAL_PHASE_JET_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S Q : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [TopologicalSpace Q]

/-- The actual clock-zero rechart is the required inverse
transition germ at every point in the overlap of original charts. -/
theorem ClassificationInput.original_tube_rechart_composes_at_overlap
    (H : ClassificationInput (M:=M) (S:=S))
    (Ψ : Q → M) (v : Q) (p j : M)
    (hΨ : ContinuousAt Ψ v)
    (hj : Ψ v ∈ (extChartAt STModel j).source) :
    ((extChartAt STModel p) ∘ Ψ) =ᶠ[𝓝 v]
      (H.rechart j p) ∘ ((extChartAt STModel j) ∘ Ψ) := by
  filter_upwards [hΨ.eventually ((isOpen_extChartAt_source j).eventually_mem hj)] with w hw
  exact (H.rechart_val hw p).symm

/-- Inverse transition derivatives are continuous in the genuine
terminal chart near any point covered by the buffered atlas. -/
theorem ClassificationInput.original_rechart_inverse_derivative_continuous_at_overlap
    (H : ClassificationInput (M:=M) (S:=S)) (p j y : M)
    (hj : y ∈ (extChartAt STModel j).source) (hp : y ∈ (extChartAt STModel p).source) :
    ContinuousAt (fderiv ℝ (H.rechart j p)) (extChartAt STModel j y) :=
  ((H.rechart_iso hj hp).smooth.fderiv_right_succ).continuousAt

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_tube_rechart_composes_at_overlap
#print axioms EMClassification.ClassificationInput.original_rechart_inverse_derivative_continuous_at_overlap