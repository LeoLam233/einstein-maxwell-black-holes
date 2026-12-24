import TOD6_HORIZON_ZERO_LEVEL_CONORMAL_SQUARE
import NULL_AREA_ACTUAL_VOLUME_CONT_R3

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Physical nullness is read from the vanishing of the exact
density, without cancelling a possibly zero density. The
determinant of the original Lorentz metric is nonzero. -/
theorem horizon_null_conormal_of_zero_density
    (G : Cov2) (r : SpaceTimeModel → ℝ) (z : SpaceTimeModel)
    (hG : (G z).det < 0)
    (hDensity : chartVolumeDensity G z *
      chartB G z (chartGradient G r z) (chartGradient G r z) = 0) :
    chartB G z (chartGradient G r z) (chartGradient G r z) = 0 := by
  have hρ : 0 < chartVolumeDensity G z := by
    unfold chartVolumeDensity
    exact Real.sqrt_pos.mpr (abs_pos.mpr hG.ne)
  exact (mul_eq_zero.mp hDensity).resolve_left hρ.ne'

end
end EMClassification
#print axioms EMClassification.horizon_null_conormal_of_zero_density

