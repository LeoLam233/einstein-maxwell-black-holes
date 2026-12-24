import NULL_AREA_GRADIENT_READ
import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_chartB_injective_of_det (G : Cov2) (y : SpaceTimeModel)
    (hD : IsUnit (G y).det) :
    Function.Injective (chartB G y) := by
  intro a b hab
  ext i
  let f := fun v : SpaceTimeModel => v i
  let k := chartGradient G f y
  have h (v : SpaceTimeModel) : chartB G y v k = v i := by
    rw [chartGradient_pair G f y v hD]
    exact congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L v) ((axisRead i).hasFDerivAt.fderiv)
  rw [← h a,← h b,hab]

end
end EMClassification
#print axioms EMClassification.horizon_chartB_injective_of_det
