import TOD6_HORIZON_ZERO_LEVEL_TEST_DERIVATIVE
import NULL_AREA_GRADIENT_READ

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The raised original physical test gradient is pointwise a scalar
multiple of the raised conormal in the zero-level test. In
particular the weak conormal integrand then has the true null norm. -/
theorem horizon_zero_level_test_gradient
    (G : Cov2) {r χ φ : SpaceTimeModel → ℝ} {z : SpaceTimeModel}
    (hr : DifferentiableAt ℝ r z) (hφ : DifferentiableAt ℝ φ z)
    (h0 : r z = 0) (hχ : ∀ᶠ y in 𝓝 z, χ y = 1) :
    chartGradient G (fun y => r y*χ y*φ y) z =
      (φ z) • chartGradient G r z := by
  have h := horizon_zero_level_test_derivative hr hφ h0 hχ
  ext i
  change ((G z)⁻¹.mulVec (fun j => chartPartial (fun y => r y*χ y*φ y) z j)) i =
    φ z * ((G z)⁻¹.mulVec (fun j => chartPartial r z j)) i
  simp only [chartPartial,h,smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end EMClassification
#print axioms EMClassification.horizon_zero_level_test_gradient

