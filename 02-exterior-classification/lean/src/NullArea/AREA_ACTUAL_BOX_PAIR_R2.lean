import NULL_AREA_ACTUAL_BOX_METRIC

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

/-- All vector pairings, including the physical null direction and
its two independent label derivatives, are read unchanged in the
affine graph box. -/
theorem nullFluxBoxMetric_bilinear (G : Cov2) (z₀ : SpaceTimeModel)
    (P : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z u v : SpaceTimeModel) :
    chartB (nullFluxBoxMetric G z₀ P) z u v =
      chartB G (z₀+P z) (P u) (P v) := by
  let B := EuclideanSpace.basisFun Ix4 ℝ
  let C := chartB (nullFluxBoxMetric G z₀ P) z
  let D := chartB G (z₀+P z)
  let Q := P.toContinuousLinearMap
  let D' : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ Q).comp (D.comp Q)
  have h (i j : Ix4) : C (B i) (B j) = D' (B i) (B j) := by
    change C ((EuclideanSpace.basisFun Ix4 ℝ) i) ((EuclideanSpace.basisFun Ix4 ℝ) j) =
      D (P ((EuclideanSpace.basisFun Ix4 ℝ) i)) (P ((EuclideanSpace.basisFun Ix4 ℝ) j))
    rw [← eAxis_eq_orthonormalBasis,← eAxis_eq_orthonormalBasis,chartB_axes]
    exact nullFluxBoxMetric_pair G z₀ P z i j
  have he : C.toLinearMap = D'.toLinearMap := by
    apply B.toBasis.ext
    intro i
    change C (B i) = D' (B i)
    have he' : (C (B i)).toLinearMap = (D' (B i)).toLinearMap := by
      apply B.toBasis.ext
      intro j
      exact h i j
    exact ContinuousLinearMap.ext (fun v => congrArg (fun F : SpaceTimeModel →ₗ[ℝ] ℝ => F v) he')
  exact congrArg (fun F : SpaceTimeModel →ₗ[ℝ] (SpaceTimeModel →L[ℝ] ℝ) => F u v) he

end
end EMClassification
#print axioms EMClassification.nullFluxBoxMetric_bilinear
