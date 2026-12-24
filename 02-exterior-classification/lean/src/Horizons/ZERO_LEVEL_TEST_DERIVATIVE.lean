import TOD6_HORIZON_GRAPH_TEST_LOCAL_DERIVATIVE

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Testing instead with r χ ψ at a point of the real graph reads
the squared conormal, since r=0, χ=1 and the only surviving
differential is ψ dr. -/
theorem horizon_zero_level_test_derivative
    {r χ φ : SpaceTimeModel → ℝ} {z : SpaceTimeModel}
    (hr : DifferentiableAt ℝ r z) (hφ : DifferentiableAt ℝ φ z)
    (h0 : r z = 0) (hχ : ∀ᶠ y in 𝓝 z, χ y = 1) :
    fderiv ℝ (fun y => r y*χ y*φ y) z = (φ z) • fderiv ℝ r z := by
  have he : (fun y => r y*χ y*φ y) =ᶠ[𝓝 z] fun y => r y*φ y := by
    filter_upwards [hχ] with y hy
    rw [hy,mul_one]
  rw [he.fderiv_eq]
  have h := hr.hasFDerivAt.mul hφ.hasFDerivAt
  change HasFDerivAt (fun y => r y * φ y)
    (r z • fderiv ℝ φ z + φ z • fderiv ℝ r z) z at h
  rw [h.fderiv,h0,zero_smul,zero_add]

end
end EMClassification
#print axioms EMClassification.horizon_zero_level_test_derivative

