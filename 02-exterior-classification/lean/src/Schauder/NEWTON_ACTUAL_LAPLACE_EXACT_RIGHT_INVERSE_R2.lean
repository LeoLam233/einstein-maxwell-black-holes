import TOD4_SCHAUDER_NEWTON_ACTUAL_LAPLACE_SOLVE_R3
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2

/-! The actual Newton operator is linear on every compact smooth
datum, and N*ΔW=W for every real compact smooth test W.
This is the exact comparison used later in the H² closure. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualNewton_convolution_raw_integrable
    (u : SpaceModel→ℝ) (hu : Continuous u) (hU : HasCompactSupport u) (x : SpaceModel) :
    Integrable (fun y=>graphNewtonPotential y*u (x-y)) volume := by
  let A := graphNewtonReflectAt x
  have hA := graphNewtonReflectAt_isometry x
  have c : Continuous (u ∘ A) := hu.comp hA.continuous
  have s : HasCompactSupport (u ∘ A) := hU.comp_isClosedEmbedding hA.isClosedEmbedding
  simpa only [smul_eq_mul,Function.comp_apply,A,graphNewtonReflectAt] using
    actualNewton_potential_locally_integrable.integrable_smul_right_of_hasCompactSupport c s

theorem actualNewton_convolution_subtracts (u v : SpaceModel→ℝ)
    (hu : Continuous u) (hU : HasCompactSupport u) (hv : Continuous v) (hV : HasCompactSupport v) :
    graphNewtonConvolution (u-v)=graphNewtonConvolution u-graphNewtonConvolution v := by
  funext x
  have U := actualNewton_convolution_raw_integrable u hu hU x
  have V := actualNewton_convolution_raw_integrable v hv hV x
  change (∫ y,graphNewtonPotential y*(u (x-y)-v (x-y)))=
    (∫ y,graphNewtonPotential y*u (x-y))-(∫ y,graphNewtonPotential y*v (x-y))
  simp_rw [mul_sub]
  exact integral_sub U V

theorem actualNewton_convolution_actual_Laplace_test
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hU : HasCompactSupport u) :
    graphNewtonConvolution (graphCoreLaplacian u)=u := by
  funext x
  let φ := u ∘ graphNewtonReflectAt x
  have φs : ContDiff ℝ ∞ φ := hu.comp (graphNewtonReflectAt_smooth x)
  have φc : HasCompactSupport φ := hU.comp_isClosedEmbedding (graphNewtonReflectAt_isometry x).isClosedEmbedding
  have H := actualNewton_fundamental_laplace_test φ φs φc
  have z : φ 0=u x := by simp [φ,graphNewtonReflectAt]
  have D (y : SpaceModel) : graphNewtonScalarLaplace φ y=graphCoreLaplacian u (x-y) :=
    graphNewtonReflectAt_laplacian u hu x y
  rw [z] at H
  simp_rw [D] at H
  exact H

theorem actualNewton_hess_convolution_actual_Laplace_test
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hU : HasCompactSupport u) :
    graphCoreHessian (graphNewtonConvolution (graphCoreLaplacian u))=graphCoreHessian u := by
  rw [actualNewton_convolution_actual_Laplace_test u hu hU]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_convolution_raw_integrable
#print axioms EMClassification.Tod4.actualNewton_convolution_subtracts
#print axioms EMClassification.Tod4.actualNewton_convolution_actual_Laplace_test
#print axioms EMClassification.Tod4.actualNewton_hess_convolution_actual_Laplace_test
