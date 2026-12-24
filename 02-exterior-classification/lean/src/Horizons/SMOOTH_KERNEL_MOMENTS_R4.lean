import TOD6_HORIZON_SMOOTH_KERNEL_DERIVATIVE_R2

open Set Filter Function MeasureTheory
open scoped Topology Convolution
namespace EMClassification
noncomputable section

/-- The exact constant and linear moments of a differentiated smooth
kernel. Compute only the constant and affine convolutions, so the
formula uses the native Haar measure and no auxiliary frame. -/
theorem horizon_smooth_kernel_moments
    (K : SpaceModel → ℝ) (hK : HasCompactSupport K) (hKc : ContDiff ℝ 1 K)
    (L : SpaceModel →L[ℝ] ℝ) (v : SpaceModel) :
    (∫ z : SpaceModel, fderiv ℝ K z v ∂(volume : Measure SpaceModel)) = 0 ∧
    (∫ z : SpaceModel, L z * fderiv ℝ K z v ∂(volume : Measure SpaceModel)) =
      -(∫ z : SpaceModel, K z ∂(volume : Measure SpaceModel))*L v := by
  let μ := (volume : Measure SpaceModel)
  let B := ContinuousLinearMap.mul ℝ ℝ
  let m := ∫ z, K z ∂μ
  have hInt : Integrable K μ := hKc.continuous.integrable_of_hasCompactSupport hK
  have hLin : Integrable (fun z => L z*K z) μ :=
    (L.continuous.mul hKc.continuous).integrable_of_hasCompactSupport hK.mul_left
  have hRead (f : SpaceModel → ℝ) (x : SpaceModel) :
      (f ⋆[B, μ] K) x = ∫ z, f (x-z)*K z ∂μ := by
    rw [← convolution_flip B]
    simp only [convolution_def,ContinuousLinearMap.flip_apply]
    rfl
  have hConst : ((fun _ : SpaceModel => (1:ℝ)) ⋆[B, μ] K) = fun _ => m := by
    funext x
    rw [hRead]
    simp only [one_mul,m]
  have hc := horizon_smooth_kernel_directional_derivative (fun _ => (1:ℝ)) K
    continuous_const.locallyIntegrable hK hKc 0 v
  change fderiv ℝ (((fun _ : SpaceModel => (1:ℝ)) ⋆[B, μ] K)) 0 v = _ at hc
  have hCD := (hasFDerivAt_const (𝕜:=ℝ) m (0 : SpaceModel)).fderiv
  rw [hConst,hCD] at hc
  simp only [zero_apply,one_mul] at hc
  refine ⟨hc.symm,?_⟩
  let C := ∫ z, L z*K z ∂μ
  have hAff : ((L : SpaceModel → ℝ) ⋆[B, μ] K) = fun x => m*L x-C := by
    funext x
    rw [hRead]
    simp_rw [map_sub,sub_mul]
    rw [integral_sub (hInt.const_mul _) hLin,integral_const_mul]
    change L x*m-C = m*L x-C
    rw [mul_comm (L x) m]
  have hd := horizon_smooth_kernel_directional_derivative (L : SpaceModel → ℝ) K
    L.continuous.locallyIntegrable hK hKc 0 v
  change fderiv ℝ ((L : SpaceModel → ℝ) ⋆[B, μ] K) 0 v = _ at hd
  rw [hAff,((L.hasFDerivAt.const_mul m).sub_const C).fderiv] at hd
  simp only [smul_apply,smul_eq_mul,zero_sub,map_neg,neg_mul,integral_neg] at hd
  change (∫ z, L z * fderiv ℝ K z v ∂μ) = -m*L v
  linarith

end
end EMClassification
#print axioms EMClassification.horizon_smooth_kernel_moments
