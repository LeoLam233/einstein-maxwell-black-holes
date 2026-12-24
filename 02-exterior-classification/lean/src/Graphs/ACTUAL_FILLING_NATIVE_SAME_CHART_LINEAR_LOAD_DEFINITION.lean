import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_RANGE_LOADS_EXACT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_CURRENT_WRITTEN_LAPLACE

/-! The linear equation is read in the same finite atlas and
the same physical density as the actual graph residual. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B]

def ActualFillingSameChartLinearLoad
    (T : ActualFillingHolderAtlas B ι) (A : ι→SpaceModel→Matrix Ix3 Ix3 ℝ)
    (b : ι→Ix3→SpaceModel→ℝ) (ρ : ι→SpaceModel→ℝ) (u f : B→ᵇℝ) : Prop :=
  ∀ i y,y∈interior (T.core i)→
    let v := u∘(T.chart i).symm
    actualNewtonMatrixContraction (A i) (graphCoreHessian v) y=
      actualGraphDriftCorrectedLoad (fun z=>ρ i z*f ((T.chart i).symm z)) (b i) v y

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingSameChartLinearLoad
