import NULL_AREA_VOLUME_PULLBACK
import NULL_AREA_SPHERE_TRUE_DENSITY_R2

open Set Filter Function
open scoped BigOperators
namespace EMClassification
noncomputable section

def spherePairMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (L : LabelPlane →L[ℝ] E) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j => G (L (labelAxis i)) (L (labelAxis j)))

def sphereTransitionMatrix (P : LabelPlane →L[ℝ] LabelPlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis P.toLinearMap

theorem sphereTransitionMatrix_det (P : LabelPlane →L[ℝ] LabelPlane) :
    (sphereTransitionMatrix P).det = P.det := LinearMap.det_toMatrix _ _

theorem labelAxis_repr (i : Fin 2) : labelAxis i = EuclideanSpace.basisFun (Fin 2) ℝ i := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

theorem labelAxis_expansion (x : LabelPlane) : (∑ i, x i • labelAxis i) = x := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.sum_repr x
  rw [show (∑ i, x i • labelAxis i) = (∑ i, ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr x) i •
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) by
      apply Finset.sum_congr rfl
      intro i _
      rw [labelAxis_repr]
      rfl]
  exact h

theorem sphereTransitionMatrix_apply (P : LabelPlane →L[ℝ] LabelPlane) (i j : Fin 2) :
    sphereTransitionMatrix P i j = P (labelAxis j) i := by
  rw [sphereTransitionMatrix,LinearMap.toMatrix_apply,labelAxis_repr]
  rfl

/-- The written two-dimensional Gram matrix is transported by the
derivative of the true sphere chart transition; this is the exact
density compatibility identity used by the intrinsic sphere area. -/
theorem spherePairMatrix_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (L : LabelPlane →L[ℝ] E)
    (P : LabelPlane →L[ℝ] LabelPlane) :
    spherePairMatrix G (L.comp P) =
      (sphereTransitionMatrix P).transpose * spherePairMatrix G L * sphereTransitionMatrix P := by
  ext i j
  simp only [spherePairMatrix,Matrix.of_apply,ContinuousLinearMap.comp_apply,Matrix.mul_apply,
    Matrix.transpose_apply,sphereTransitionMatrix_apply,Finset.sum_mul]
  conv_lhs => rw [← labelAxis_expansion (P (labelAxis i)),← labelAxis_expansion (P (labelAxis j))]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem spherePairDensity_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (L : LabelPlane →L[ℝ] E)
    (P : LabelPlane →L[ℝ] LabelPlane) :
    Real.sqrt |(spherePairMatrix G (L.comp P)).det| =
      |P.det| * Real.sqrt |(spherePairMatrix G L).det| := by
  rw [spherePairMatrix_comp,chartVolume_pullback,sphereTransitionMatrix_det]

end
end EMClassification
#print axioms EMClassification.spherePairMatrix_comp
#print axioms EMClassification.spherePairDensity_comp
