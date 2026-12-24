import TOD6_HORIZON_GENERATOR_ACTUAL_CHART_IVP_SMOOTH_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_WRITTEN_R4
import TOD6_HORIZON_GENERATOR_NULL_NONORTHOGONAL_SMOOTH

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- A true smooth writing of the canonical original exponential.
The field in the cutoff solver is allowed to vary with the chart;
all charts compute the same genuine physical phase flight. -/
theorem actualExpBase_written_contDiffAt_infty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hp : O ⊆ (extChartAt STModel p).target)
    (hA : ∀ w ∈ A.U, ContDiffAt ℝ ∞ A.sol w)
    {x : E} {u : E → GeodesicState}
    (hu : ContDiffAt ℝ ∞ u x) (hx : u x ∈ A.domain) :
    ContDiffAt ℝ ∞ (fun y => extChartAt STModel p
      (H.actualExpBase (phaseOut p (u y)))) x := by
  apply ((A.actual_exp_contDiffAt_infty hA hx).comp x hu).congr_of_eventuallyEq
  filter_upwards [hu.continuousAt.eventually (A.domain_open.mem_nhds hx)] with y hy
  exact H.actualExpBase_in_same_written_chart p A hp hy

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualExpBase_written_contDiffAt_infty