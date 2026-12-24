import TOD6_HORIZON_SMOOTH_KERNEL_DERIVATIVE_R2

open Set Filter Function MeasureTheory
open scoped Topology Convolution ContDiff
namespace EMClassification
noncomputable section

/-- Radius scaling is performed in the input and the evaluation
point, so the normalized kernel and Haar measure are exactly fixed. -/
def horizonScaledMollification (f K : SpaceModel → ℝ) (r : ℝ) : SpaceModel → ℝ :=
  fun x => ∫ z : SpaceModel, f (x-r • z)*K z ∂(volume : Measure SpaceModel)

theorem horizonScaledMollification_convolution
    (f K : SpaceModel → ℝ) {r : ℝ} (hr : r ≠ 0) :
    let fᵣ := fun u : SpaceModel => f (r • u)
    let M := r⁻¹ • ContinuousLinearMap.id ℝ SpaceModel
    horizonScaledMollification f K r =
      (fᵣ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) ∘ M := by
  dsimp only
  funext x
  unfold horizonScaledMollification
  rw [← convolution_flip (ContinuousLinearMap.mul ℝ ℝ)]
  simp only [convolution_def,ContinuousLinearMap.flip_apply,Function.comp_apply,
    smul_apply,ContinuousLinearMap.id_apply]
  change (∫ z : SpaceModel, f (x-r • z)*K z) =
    ∫ z : SpaceModel, f (r • (r⁻¹ • x-z))*K z
  simp only [smul_sub,smul_smul,mul_inv_cancel₀ hr,one_smul]

theorem horizonScaledMollification_contDiff
    (f K : SpaceModel → ℝ) (hf : Continuous f)
    (hK : HasCompactSupport K) {n : ℕ∞} (hKc : ContDiff ℝ n K)
    {r : ℝ} (hr : r ≠ 0) :
    ContDiff ℝ n (horizonScaledMollification f K r) := by
  rw [horizonScaledMollification_convolution f K hr]
  let g := fun u : SpaceModel => f (r • u)
  have hg : Continuous g := hf.comp (r • ContinuousLinearMap.id ℝ SpaceModel).continuous
  exact (hK.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hg.locallyIntegrable hKc).comp
    ((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ SpaceModel).contDiff

theorem horizonScaledMollification_fderiv
    (f K : SpaceModel → ℝ) (hf : Continuous f)
    (hK : HasCompactSupport K) (hKc : ContDiff ℝ 1 K)
    {r : ℝ} (hr : r ≠ 0) (x v : SpaceModel) :
    fderiv ℝ (horizonScaledMollification f K r) x v =
      (∫ z : SpaceModel, f (x-r • z)*fderiv ℝ K z v ∂(volume : Measure SpaceModel))/r := by
  let g := fun u : SpaceModel => f (r • u)
  let L := ContinuousLinearMap.mul ℝ ℝ
  let M := (r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ SpaceModel
  have hg : Continuous g := hf.comp (r • ContinuousLinearMap.id ℝ SpaceModel).continuous
  have hd := hK.hasFDerivAt_convolution_right (μ:=(volume : Measure SpaceModel)) L hg.locallyIntegrable hKc (M x)
  have hComp := hd.comp x M.hasFDerivAt
  rw [horizonScaledMollification_convolution f K hr,hComp.fderiv,ContinuousLinearMap.comp_apply]
  rw [← hd.fderiv,horizon_smooth_kernel_directional_derivative g K hg.locallyIntegrable hK hKc]
  change (∫ z : SpaceModel, f (r • (r⁻¹ • x-z)) * fderiv ℝ K z (r⁻¹ • v)) = _
  simp only [smul_sub,smul_smul,mul_inv_cancel₀ hr,one_smul,map_smul,smul_eq_mul]
  calc
    _ = ∫ z : SpaceModel, r⁻¹ * (f (x-r • z) * fderiv ℝ K z v) := by
      congr 1
      funext z
      ring
    _ = _ := by rw [integral_const_mul,div_eq_mul_inv,mul_comm]

end
end EMClassification
#print axioms EMClassification.horizonScaledMollification_convolution
#print axioms EMClassification.horizonScaledMollification_contDiff
#print axioms EMClassification.horizonScaledMollification_fderiv
