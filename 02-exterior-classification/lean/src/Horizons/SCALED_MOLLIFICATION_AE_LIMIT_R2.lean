import TOD6_HORIZON_KERNEL_DERIVATIVE_LIMIT_R4
import TOD6_HORIZON_SMOOTH_KERNEL_MOMENTS_R4
import TOD6_HORIZON_SCALED_MOLLIFICATION_R3
import Mathlib.Analysis.Calculus.Rademacher

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- For the actual fixed-mass mollifier, the same-direction derivative
converges almost everywhere to the genuine Fréchet derivative. This
does not assume any translated differentiability statement. -/
theorem horizonScaledMollification_fderiv_ae_limit
    (f K : SpaceModel → ℝ) {C : NNReal} (hf : LipschitzWith C f)
    (hK : HasCompactSupport K) (hKc : ContDiff ℝ 1 K)
    (hMass : (∫ z : SpaceModel, K z) = 1)
    (v : SpaceModel) {M : ℝ} (hM : 0 ≤ M)
    (hSupport : ∀ z, fderiv ℝ K z v ≠ 0 → ‖z‖ ≤ M)
    (hDc : HasCompactSupport (fun z => fderiv ℝ K z v))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume : Measure SpaceModel),
      Tendsto (fun n => fderiv ℝ (horizonScaledMollification f K (r n)) x v)
        atTop (𝓝 (fderiv ℝ f x v)) := by
  let D := fun z => fderiv ℝ K z v
  have hDcont : Continuous D := (hKc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hD : Integrable D volume := hDcont.integrable_of_hasCompactSupport hDc
  have hW : Integrable (fun z => ‖z‖*|D z|) (volume : Measure SpaceModel) :=
    (continuous_norm.mul hDcont.abs).integrable_of_hasCompactSupport hDc.abs.mul_left
  filter_upwards [hf.ae_differentiableAt (μ:=(volume : Measure SpaceModel))] with x hx
  have hLin : Integrable (fun z => fderiv ℝ f x z*D z) (volume : Measure SpaceModel) :=
    ((fderiv ℝ f x).continuous.mul hDcont).integrable_of_hasCompactSupport hDc.mul_left
  have hF (n : ℕ) : Integrable (fun z => f (x-r n • z)*D z) (volume : Measure SpaceModel) := by
    exact ((hf.continuous.comp (continuous_const.sub (r n • ContinuousLinearMap.id ℝ SpaceModel).continuous)).mul
      hDcont).integrable_of_hasCompactSupport hDc.mul_left
  obtain ⟨hD₀,hMom⟩ := horizon_smooth_kernel_moments K hK hKc (fderiv ℝ f x) v
  rw [hMass,neg_one_mul] at hMom
  have hLim := horizon_kernel_derivative_limit volume D hx.hasFDerivAt hM hSupport
    hD hLin hW hD₀ hMom r hr hr₀ hF
  exact hLim.congr' (Eventually.of_forall fun n =>
    (horizonScaledMollification_fderiv f K hf.continuous hK hKc (hr n).ne' x v).symm)

end
end EMClassification
#print axioms EMClassification.horizonScaledMollification_fderiv_ae_limit
