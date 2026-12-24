import NULL_AREA_DIVERGENCE_TRACE_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_MIXED_RICCI_R3
import TOD6_HORIZON_CHART_BILINEAR_DETERMINANT_INJECTIVE

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizonGeneratorConnectionForm (G : Cov2) (k : SpaceTimeModel → SpaceTimeModel)
    (y t : SpaceTimeModel) (a : SpaceTimeModel) : ℝ :=
  chartB G y (chartCovariantVectorSlot G k y a) t / chartB G y (k y) t

theorem horizon_generator_radical_connection_form
    (G : Cov2) (k : SpaceTimeModel → SpaceTimeModel) (y t a : SpaceTimeModel)
    (hD : IsUnit (G y).det) (hT : chartB G y (k y) t ≠ 0)
    (hShape : ∀ w, chartB G y (k y) w = 0 →
      chartB G y (chartCovariantVectorSlot G k y a) w = 0) :
    chartCovariantVectorSlot G k y a = horizonGeneratorConnectionForm G k y t a • k y := by
  apply horizon_chartB_injective_of_det G y hD
  ext v
  rw [map_smul,smul_apply,smul_eq_mul]
  exact horizon_chart_covector_proportional
    (chartB G y (chartCovariantVectorSlot G k y a))
    (chartB G y (k y)) t hT hShape v

end
end EMClassification
#print axioms EMClassification.horizon_generator_radical_connection_form
