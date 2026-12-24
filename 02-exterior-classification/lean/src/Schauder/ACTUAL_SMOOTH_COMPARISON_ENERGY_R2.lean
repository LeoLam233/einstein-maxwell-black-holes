import TOD4_SCHAUDER_NEWTON_ACTUAL_LAPLACE_EXACT_RIGHT_INVERSE_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_FULL_ENERGY_R5

/-! Exact energy of the original approximate compact H² field
minus a second genuine Newton output. The comparison is a
single Newton datum ΔW−f, not an independent graph solve. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_directional_smooth_sub (a : SpaceModel) (u v : SpaceModel→ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    graphDir a (u-v)=graphDir a u-graphDir a v := by
  funext x
  change fderiv ℝ (u-v) x a=(fderiv ℝ u x) a-(fderiv ℝ v x) a
  rw [fderiv_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x),
    sub_apply]

theorem actualGraph_Hessian_smooth_sub (u v : SpaceModel→ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : SpaceModel) (i j : Ix3) :
    graphCoreHessian (u-v) x i j=graphCoreHessian u x i j-graphCoreHessian v x i j := by
  unfold graphCoreHessian
  rw [actualGraph_directional_smooth_sub _ u v hu hv]
  exact congrFun (actualGraph_directional_smooth_sub _ _ _
    (graphDir_smooth _ _ hu) (graphDir_smooth _ _ hv)) x

theorem actualGraph_compact_Hessian_energy_same_comparison
    (W f : SpaceModel→ℝ) (Wc : ContDiff ℝ ∞ W) (WK : HasCompactSupport W)
    (fC : ContDiff ℝ ∞ f) (fK : HasCompactSupport f)
    (S : ℝ) (hS : 0<S)
    (supp : tsupport (graphCoreLaplacian W-f)⊆closedBall (0:SpaceModel) S) :
    (∫ x,∑ i : Ix3,∑ j : Ix3,
      (graphCoreHessian W x i j-graphCoreHessian (graphNewtonConvolution f) x i j)^2)=
      ∫ x,(graphCoreLaplacian W x-f x)^2 := by
  have LC : ContDiff ℝ ∞ (graphCoreLaplacian W) := by
    unfold graphCoreLaplacian
    simp only [Fin.sum_univ_three]
    exact ((graphCoreHessian_smooth W Wc 0 0).add (graphCoreHessian_smooth W Wc 1 1)).add (graphCoreHessian_smooth W Wc 2 2)
  have LK : HasCompactSupport (graphCoreLaplacian W) := by
    unfold graphCoreLaplacian
    simp only [Fin.sum_univ_three]
    exact ((graphCoreHessian_compact W WK 0 0).add (graphCoreHessian_compact W WK 1 1)).add
      (graphCoreHessian_compact W WK 2 2)
  have T := actualNewton_original_convolution_Hessian_L2_identity
    (graphCoreLaplacian W-f) (LC.sub fC) (LK.sub fK) S hS supp
  rw [actualNewton_convolution_subtracts _ f LC.continuous LK fC.continuous fK,
    actualNewton_convolution_actual_Laplace_test W Wc WK] at T
  simp_rw [actualGraph_Hessian_smooth_sub W (graphNewtonConvolution f) Wc
    (actualNewton_convolution_smooth f fK fC),Pi.sub_apply] at T
  exact T

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_directional_smooth_sub
#print axioms EMClassification.Tod4.actualGraph_Hessian_smooth_sub
#print axioms EMClassification.Tod4.actualGraph_compact_Hessian_energy_same_comparison
