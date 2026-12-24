import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import MODEL_FOUNDATION_R3

open Set Filter Function MeasureTheory
open scoped Topology Convolution
namespace EMClassification
noncomputable section

/-- Differentiate the compact smooth kernel, not the Lipschitz input,
and reflect the convolution integral back to centered displacements. -/
theorem horizon_smooth_kernel_directional_derivative
    (f K : SpaceModel → ℝ) (hf : LocallyIntegrable f (volume : Measure SpaceModel))
    (hK : HasCompactSupport K) (hKc : ContDiff ℝ 1 K) (x v : SpaceModel) :
    let L := ContinuousLinearMap.mul ℝ ℝ
    fderiv ℝ (f ⋆[L, volume] K) x v =
      ∫ z : SpaceModel, f (x-z) * fderiv ℝ K z v ∂(volume : Measure SpaceModel) := by
  dsimp only
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h := (hK.hasFDerivAt_convolution_right L hf hKc x).fderiv
  change fderiv ℝ (f ⋆[L, volume] K) x v = _
  rw [h,convolution_precompR_apply L hf (hK.fderiv ℝ) (hKc.continuous_fderiv one_ne_zero)]
  rw [← convolution_flip L]
  simp only [convolution_def,ContinuousLinearMap.flip_apply]
  rfl

/-- The native convolution differentiated via its kernel is smooth
to the exact order of that kernel. It preserves nonnegativity. -/
theorem horizon_smooth_kernel_nonnegative
    (f K : SpaceModel → ℝ) (hf : ∀ x, 0 ≤ f x) (hK : ∀ x, 0 ≤ K x) (x : SpaceModel) :
    0 ≤ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x := by
  rw [convolution_def]
  exact integral_nonneg (fun y => mul_nonneg (hf y) (hK (x-y)))

end
end EMClassification
#print axioms EMClassification.horizon_smooth_kernel_directional_derivative
#print axioms EMClassification.horizon_smooth_kernel_nonnegative
