import TOD4_HODGE_MATRIX_NATURALITY_R2

/-! The genuine stress tensor of EINSTEIN_MAXWELL under an arbitrary
real invertible tangent-frame change. This is not restricted to a
particular stationary parameter action or a timelike generator. -/
namespace EMClassification.Tod4
open scoped BigOperators
noncomputable section

def emStressRaisedScalar (g F : FourMatrix) : ℝ :=
  matrixFrobeniusRead ((g⁻¹*F)*(g⁻¹).transpose) F

def emStressPointMatrix (g F : FourMatrix) : FourMatrix :=
  F*g⁻¹*F.transpose - (emStressRaisedScalar g F / 4) • g

theorem emStressPointMatrix_is_actual (g F : Cov2) (x : SpaceTimeModel) (i j : Ix4) :
    emStressPointMatrix (g x) (F x) i j = emStress g F x i j := by
  have hq : ((F x) * (g x)⁻¹ * (F x).transpose) i j =
      ∑ a : Ix4, ∑ b : Ix4, F x i a * ((g x)⁻¹) a b * F x j b := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    exact Finset.sum_comm
  have ht : emStressRaisedScalar (g x) (F x) =
      ∑ a : Ix4, ∑ b : Ix4, F x a b * raiseTwo g F x a b := by
    unfold emStressRaisedScalar
    rw [raiseTwo_matrix_product]
    rfl
  unfold emStressPointMatrix emStress
  rw [Matrix.sub_apply,hq,Matrix.smul_apply,smul_eq_mul,ht]
  ring

theorem actualInverseMetric_congruence
    (g g' J : FourMatrix) (hg : IsUnit g.det) (hg' : IsUnit g'.det)
    (hJ : IsUnit J.det) (hMet : g' = J.transpose*g*J) :
    J*g'⁻¹*J.transpose = g⁻¹ := by
  have h := actualRaisedTensor_covariance g g' g g' J hg hg' hJ hMet hMet
  simp only [Matrix.nonsing_inv_mul g hg,Matrix.nonsing_inv_mul g' hg',one_mul] at h
  have ht := congrArg Matrix.transpose h
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,mul_assoc] using ht

theorem emStressRaisedScalar_covariant
    (g g' F F' J : FourMatrix)
    (hg : IsUnit g.det) (hg' : IsUnit g'.det) (hJ : IsUnit J.det)
    (hMet : g' = J.transpose*g*J) (hForm : F' = J.transpose*F*J) :
    emStressRaisedScalar g' F' = emStressRaisedScalar g F := by
  unfold emStressRaisedScalar
  calc
    _ = matrixFrobeniusRead ((g'⁻¹*F')*(g'⁻¹).transpose) (J.transpose*F*J) :=
      congrArg _ hForm
    _ = matrixFrobeniusRead (J*((g'⁻¹*F')*(g'⁻¹).transpose)*J.transpose) F :=
      matrixFrobenius_read_pull J F _
    _ = _ := by rw [actualRaisedTensor_covariance g g' F F' J hg hg' hJ hMet hForm]

theorem emStressPointMatrix_covariant
    (g g' F F' J : FourMatrix)
    (hg : IsUnit g.det) (hg' : IsUnit g'.det) (hJ : IsUnit J.det)
    (hMet : g' = J.transpose*g*J) (hForm : F' = J.transpose*F*J) :
    emStressPointMatrix g' F' = J.transpose*emStressPointMatrix g F*J := by
  have hRic : F'*g'⁻¹*F'.transpose = J.transpose*(F*g⁻¹*F.transpose)*J := by
    rw [hForm,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _ = J.transpose*(F*(J*g'⁻¹*J.transpose)*F.transpose)*J := by noncomm_ring
      _ = _ := by rw [actualInverseMetric_congruence g g' J hg hg' hJ hMet]
  unfold emStressPointMatrix
  rw [hRic,emStressRaisedScalar_covariant g g' F F' J hg hg' hJ hMet hForm,hMet]
  rw [mul_sub,sub_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul]

theorem actualEmStress_covariant
    (g g' F F' : Cov2) (x x' : SpaceTimeModel) (J : FourMatrix)
    (hg : IsUnit (g x).det) (hg' : IsUnit (g' x').det) (hJ : IsUnit J.det)
    (hMet : g' x' = J.transpose*g x*J) (hForm : F' x' = J.transpose*F x*J) :
    Matrix.of (fun i j : Ix4 => emStress g' F' x' i j) =
      J.transpose*Matrix.of (fun i j : Ix4 => emStress g F x i j)*J := by
  have e₁ : Matrix.of (fun i j : Ix4 => emStress g' F' x' i j) = emStressPointMatrix (g' x') (F' x') := by
    ext i j
    exact (emStressPointMatrix_is_actual g' F' x' i j).symm
  have e₂ : Matrix.of (fun i j : Ix4 => emStress g F x i j) = emStressPointMatrix (g x) (F x) := by
    ext i j
    exact (emStressPointMatrix_is_actual g F x i j).symm
  rw [e₁,e₂]
  exact emStressPointMatrix_covariant _ _ _ _ J hg hg' hJ hMet hForm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.emStressPointMatrix_is_actual
#print axioms EMClassification.Tod4.actualInverseMetric_congruence
#print axioms EMClassification.Tod4.emStressPointMatrix_covariant
#print axioms EMClassification.Tod4.actualEmStress_covariant