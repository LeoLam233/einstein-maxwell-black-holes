import TOD6_PHYSICAL_AFFINE_GRAPH_GAUSS_R2
import TOD6_AFFINE_GRAPH_POINT_FLUX

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The vertical cutoff used to lift a base test is identically
one where its graph germ contributes. This gives precisely the
horizontal derivative in the original divergence pairing. -/
theorem horizon_graph_test_local_derivative
    (χ : SpaceTimeModel → ℝ) (ψ : SpaceModel → ℝ)
    (z : SpaceTimeModel)
    (hχ : ∀ᶠ y in 𝓝 z, χ y = 1) :
    fderiv ℝ (fun y => χ y * ψ (nullAreaGraphProjection y)) z =
      fderiv ℝ (ψ ∘ nullAreaGraphProjection) z := by
  have h : (fun y => χ y*ψ (nullAreaGraphProjection y)) =ᶠ[𝓝 z]
      ψ ∘ nullAreaGraphProjection := by
    filter_upwards [hχ] with y hy
    rw [hy,one_mul,Function.comp_apply]
  exact h.fderiv_eq

end
end EMClassification
#print axioms EMClassification.horizon_graph_test_local_derivative

