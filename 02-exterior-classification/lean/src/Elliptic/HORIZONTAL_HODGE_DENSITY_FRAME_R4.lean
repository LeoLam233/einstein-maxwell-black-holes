import TOD4_HORIZONTAL_MAXWELL_DENSITY_DIVERGENCE_R4
import TOD4_HORIZONTAL_SAME_FIELD_CURVATURE_OUT

/-! The actual horizontal volume insertion in a nonorthonormal
basis. This converts the same physical E,B,c computed in an
oriented orthonormal frame into the density components used in
C30R (hdiv), without changing the ambient Hodge orientation. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry Matrix
open scoped Matrix BigOperators
noncomputable section

def horizontalVolumeMatrix (u : V3) : Matrix Ix3 Ix3 ℝ :=
  fun i j => horizontalCurvatureMatrix u i j

theorem horizontalCurvature_volume_natural (J : Matrix Ix3 Ix3 ℝ) (u : V3) :
    J.transpose*horizontalVolumeMatrix (J *ᵥ u)*J =
      J.det • horizontalVolumeMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [horizontalVolumeMatrix,horizontalCurvatureMatrix,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.det_fin_three,
      Matrix.transpose_apply,Fin.sum_univ_succ,smul_eq_mul] <;> ring

theorem horizontalVolumeCoordinate_density_actual (J h : Matrix Ix3 Ix3 ℝ)
    (hJ : 0<J.det) (hH : h=J.transpose*J) :
    Real.sqrt h.det=J.det := by
  rw [hH,Matrix.det_mul,Matrix.det_transpose,←pow_two,Real.sqrt_sq hJ.le]

theorem horizontalCurvature_density_read_inverse
    (ρ : ℝ) (hρ : ρ≠0) (Ω : M3) (hSk : ∀ i j,Ω i j = -Ω j i) :
    ρ • horizontalCurvatureMatrix (horizontalCurvatureDensityRead ρ Ω) = Ω := by
  have hd (i : Ix3) : Ω i i=0 := by linarith only [hSk i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [horizontalCurvatureMatrix,horizontalCurvatureDensityRead,
      horizontalCyclicFirst,horizontalCyclicSecond,smul_eq_mul,hd,
      hSk 0 2,hSk 1 0,hSk 2 1] <;> field_simp

theorem actualHorizontal_volume_reads_same_field
    (J h : Matrix Ix3 Ix3 ℝ) (E B : V3) (f g : Matrix Ix3 Ix3 ℝ) (hJ : IsUnit J.det) (hPos : 0<J.det)
    (hH : h=J.transpose*J)
    (hF : f=J.transpose*(-horizontalVolumeMatrix B)*J)
    (hG : g=J.transpose*horizontalVolumeMatrix E*J) :
    f= -(Real.sqrt h.det • horizontalVolumeMatrix (J⁻¹ *ᵥ B)) ∧
    g= Real.sqrt h.det • horizontalVolumeMatrix (J⁻¹ *ᵥ E) := by
  have hD := horizontalVolumeCoordinate_density_actual J h hPos hH
  have hID (u : V3) : J *ᵥ (J⁻¹ *ᵥ u)=u := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv J hJ,Matrix.one_mulVec]
  have read (u : V3) :
      J.transpose*horizontalVolumeMatrix u*J = Real.sqrt h.det • horizontalVolumeMatrix (J⁻¹ *ᵥ u) := by
    rw [hD]
    simpa only [hID] using horizontalCurvature_volume_natural J (J⁻¹ *ᵥ u)
  constructor
  · rw [hF,Matrix.mul_neg,Matrix.neg_mul,read]
  · rw [hG,read]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalCurvature_volume_natural
#print axioms EMClassification.Tod4.horizontalVolumeCoordinate_density_actual
#print axioms EMClassification.Tod4.horizontalCurvature_density_read_inverse
#print axioms EMClassification.Tod4.actualHorizontal_volume_reads_same_field