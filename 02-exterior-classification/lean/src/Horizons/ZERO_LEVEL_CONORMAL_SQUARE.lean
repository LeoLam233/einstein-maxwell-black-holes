import TOD6_HORIZON_ZERO_LEVEL_TEST_GRADIENT
import NULL_AREA_GRAPH_FLUX_LINEAR_READ_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Direct read of the conormal square in the actual graph flux,
after replacing the test with r χ ψ. The formula stays in the
physical chart's original metric and volume density. -/
theorem horizon_zero_level_test_conormal_square
    (G : Cov2) {r χ φ : SpaceTimeModel → ℝ} {z : SpaceTimeModel}
    (hr : DifferentiableAt ℝ r z) (hφ : DifferentiableAt ℝ φ z)
    (h0 : r z = 0) (hχ : ∀ᶠ y in 𝓝 z, χ y = 1)
    (hG : IsUnit (G z).det) :
    chartVolumeDensity G z *
      fderiv ℝ r z (chartGradient G (fun y => r y*χ y*φ y) z) =
    φ z * (chartVolumeDensity G z * chartB G z (chartGradient G r z) (chartGradient G r z)) := by
  rw [horizon_zero_level_test_gradient G hr hφ h0 hχ,map_smul,smul_eq_mul,
    ← chartGradient_pair G r z (chartGradient G r z) hG]
  ring

end
end EMClassification
#print axioms EMClassification.horizon_zero_level_test_conormal_square

