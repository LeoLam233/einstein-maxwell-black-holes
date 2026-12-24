import TOD4_GRAPH_WEAK_COMPLETION_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_L2_TEST_PAIRING_LIMIT_R3

/-! Closed filling chart weak derivatives use the true
L² completion of the same scalar and weighted chart slots.
The local adjoint probes include the one physical volume
and the square-partition factor, rather than differentiating
that factor as if it were the scalar itself. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B F E : Type*} [MeasurableSpace B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

theorem actualFilling_L2_completion_reads_one_true_weak_chart_derivative
    (μ : Measure B) (ν : Measure E) (O : Opens E) (a : E)
    (D : Submodule ℝ (StationaryGraphHilbertPair
      (StationaryGraphSpaceScalar μ) (StationaryGraphSpaceGradient μ F)))
    (U : StationaryGraphCompleted D) (u g : E→ℝ)
    (S : {p : E→ℝ//SmoothLocalTest O p}→StationaryGraphSpaceScalar μ)
    (V : {p : E→ℝ//SmoothLocalTest O p}→StationaryGraphSpaceGradient μ F)
    (core : ∀ p,∀ w∈D,
       (∫ x,inner ℝ (S p x) (stationaryGraphScalarRead w x) ∂μ)+
       (∫ x,inner ℝ (V p x) (stationaryGraphGradientRead w x) ∂μ)=0)
    (scalar : ∀ p,(∫ x,inner ℝ (S p x) (stationaryGraphCompleteScalar D U x) ∂μ)=
      ∫ y,chartDirectional a p.val y*u y ∂ν)
    (gradient : ∀ p,(∫ x,inner ℝ (V p x) (stationaryGraphCompleteGradient D U x) ∂μ)=
      ∫ y,p.val y*g y ∂ν) :
    TestedWeakDerivative ν O a u g := by
  intro p test
  let q : {p : E→ℝ//SmoothLocalTest O p} := ⟨p,test⟩
  have c := actualStationaryGraphWeakIntegrals_pass_to_completion μ D (S q) (V q) (core q) U
  rw [scalar q,gradient q] at c
  rw [add_comm] at c
  exact eq_neg_of_add_eq_zero_left c

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_L2_completion_reads_one_true_weak_chart_derivative
