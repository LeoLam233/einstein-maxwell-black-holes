import NULL_AREA_SPHERE_DENSITY_CHANGE_R2

open Set Filter Function
open scoped BigOperators
namespace EMClassification
noncomputable section

def spherePairMatrixTopo {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (L : LabelPlane →L[ℝ] E) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j => G (L (labelAxis i)) (L (labelAxis j)))

/-- The written two-dimensional Gram matrix is transported by the
derivative of the true sphere chart transition; this is the exact
density compatibility identity used by the intrinsic sphere area. -/
theorem spherePairMatrixTopo_comp {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (L : LabelPlane →L[ℝ] E)
    (P : LabelPlane →L[ℝ] LabelPlane) :
    spherePairMatrixTopo G (L.comp P) =
      (sphereTransitionMatrix P).transpose * spherePairMatrixTopo G L * sphereTransitionMatrix P := by
  ext i j
  simp only [spherePairMatrixTopo,Matrix.of_apply,ContinuousLinearMap.comp_apply,Matrix.mul_apply,
    Matrix.transpose_apply,sphereTransitionMatrix_apply,Finset.sum_mul]
  conv_lhs => rw [← labelAxis_expansion (P (labelAxis i)),← labelAxis_expansion (P (labelAxis j))]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem spherePairDensityTopo_comp {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (L : LabelPlane →L[ℝ] E)
    (P : LabelPlane →L[ℝ] LabelPlane) :
    Real.sqrt |(spherePairMatrixTopo G (L.comp P)).det| =
      |P.det| * Real.sqrt |(spherePairMatrixTopo G L).det| := by
  rw [spherePairMatrixTopo_comp,chartVolume_pullback,sphereTransitionMatrix_det]

end
end EMClassification
#print axioms EMClassification.spherePairMatrixTopo_comp
#print axioms EMClassification.spherePairDensityTopo_comp
