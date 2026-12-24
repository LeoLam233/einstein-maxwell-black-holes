import integration_tod3.StationarySourceCovariance
import integration_tod3.StationaryRicciVariation
import TOD4_EMSTRESS_MATRIX_COVARIANCE_R2
import TOD4_LORENTZ_HODGE_SQUARE_R6

/-! Polarized Einstein stress for the same physical Lorentz
frame and the same inverse. The computation is carried out in
the genuine positive orthonormal frame and transported through
both true covariant slots, including its trace term. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
open Tod4
open StationaryRicci (innerMixed fullInner)
noncomputable section

def polarRealPoint (g F K : R4) : R4 :=
  F*g⁻¹*K.transpose+K*g⁻¹*F.transpose-
    (matrixFrobeniusRead (g⁻¹*F*(g⁻¹).transpose) K/2) • g

theorem actual_polarRealPoint_covariant
    (g g' F F' K K' J : R4)
    (hg : IsUnit g.det) (hg' : IsUnit g'.det) (hJ : IsUnit J.det)
    (hMet : g'=J.transpose*g*J)
    (hF : F'=J.transpose*F*J) (hK : K'=J.transpose*K*J) :
    polarRealPoint g' F' K'=J.transpose*polarRealPoint g F K*J := by
  have cross (L L' R R' : R4) (hL : L'=J.transpose*L*J) (hR : R'=J.transpose*R*J) :
      L'*g'⁻¹*(R').transpose=J.transpose*(L*g⁻¹*R.transpose)*J := by
    rw [hL,hR,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _ = J.transpose*(L*(J*g'⁻¹*J.transpose)*R.transpose)*J := by noncomm_ring
      _ = _ := by rw [actualInverseMetric_congruence g g' J hg hg' hJ hMet]
  have trace : matrixFrobeniusRead (g'⁻¹*F'*(g'⁻¹).transpose) K' =
      matrixFrobeniusRead (g⁻¹*F*(g⁻¹).transpose) K := by
    rw [hK,matrixFrobenius_read_pull,actualRaisedTensor_covariance g g' F F' J hg hg' hJ hMet hF]
  unfold polarRealPoint
  rw [cross F F' K K' hF hK,cross K K' F F' hK hF,trace,hMet]
  simp only [mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem actual_polarRealPoint_same (g F : R4) :
    polarRealPoint g F F=(2:ℝ) • emStressPointMatrix g F := by
  ext b c
  simp only [polarRealPoint,emStressPointMatrix,emStressRaisedScalar,Matrix.sub_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem actual_lorentz_normal_matrix :
    ηLorentzFour=Matrix.diagonal lorentzSign := by
  unfold ηLorentzFour Recovery.mpChartDiagonal
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [lorentzSign]

theorem actual_lorentz_normal_inverse :
    ηLorentzFour⁻¹=Matrix.diagonal lorentzSign := by
  have hU : IsUnit ηLorentzFour.det := by
    rw [ηLorentzFour_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have h2 : ηLorentzFour*ηLorentzFour=1 := by
    rw [actual_lorentz_normal_matrix,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      fin_cases i <;> norm_num [Matrix.diagonal_apply,Matrix.one_apply,lorentzSign]
    · simp [h]
  calc
    ηLorentzFour⁻¹ = ηLorentzFour⁻¹*(ηLorentzFour*ηLorentzFour) := by rw [h2,mul_one]
    _ = ηLorentzFour := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ hU,one_mul]
    _ = _ := actual_lorentz_normal_matrix

theorem actual_normal_polarRealPoint (P Q : Two) (b c : Ix) :
    polarRealPoint ηLorentzFour (complexReMatrix P) (complexReMatrix Q) b c=
      realTwoContraction P Q b c+realTwoContraction Q P b c-
        realFullContraction P Q/2*orthoMetric b c := by
  classical
  have d (i j : Ix) : ηLorentzFour i j=orthoMetric i j := by
    simp only [actual_lorentz_normal_matrix,Matrix.diagonal_apply,orthoMetric]
  have cross (R S : Two) :
      (complexReMatrix R*ηLorentzFour⁻¹*(complexReMatrix S).transpose) b c=realTwoContraction R S b c := by
    rw [actual_lorentz_normal_inverse]
    simp [Matrix.mul_apply,Matrix.diagonal_apply,Matrix.transpose_apply,mul_ite,
      realTwoContraction,complexReMatrix,realTwo,mul_comm,mul_left_comm]
  have trace : matrixFrobeniusRead (ηLorentzFour⁻¹*complexReMatrix P*(ηLorentzFour⁻¹).transpose)
      (complexReMatrix Q)=realFullContraction P Q := by
    change (∑ i,∑ j,complexReMatrix Q i j*
      (ηLorentzFour⁻¹*complexReMatrix P*(ηLorentzFour⁻¹).transpose) i j)=_
    simp [actual_lorentz_normal_inverse,Matrix.diagonal_transpose,Matrix.diagonal_mul,Matrix.mul_diagonal,
      realFullContraction,complexReMatrix,realTwo,mul_assoc,mul_comm,mul_left_comm]
  unfold polarRealPoint
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,d,cross,trace]

theorem actual_Hermitian_normal_polarized (e k : Electric) :
    sourcePairMatrix ηLorentzFour⁻¹ (selfDual e) (selfDual k)=
      polarRealPoint ηLorentzFour (complexReMatrix (selfDual e)) (complexReMatrix (selfDual k)) := by
  ext b c
  rw [actual_sourcePairMatrix_read,actual_lorentz_normal_inverse,actual_Hermitian_diagonal_read,
    actual_normal_polarRealPoint]
  exact actual_Hermitian_stress_polarized e k b c

theorem actual_Hermitian_true_polarized
    (g J : R4) (P Q : Two) (e k : Electric)
    (hg : IsUnit g.det) (hJ : IsUnit J.det) (hMet : g=J.transpose*ηLorentzFour*J)
    (hP : P=pullActualTwo (fun a i=>(J a i:ℂ)) (selfDual e))
    (hQ : Q=pullActualTwo (fun a i=>(J a i:ℂ)) (selfDual k)) :
    sourcePairMatrix g⁻¹ P Q=polarRealPoint g (complexReMatrix P) (complexReMatrix Q) := by
  have hη : IsUnit ηLorentzFour.det := by rw [ηLorentzFour_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hInv := actualInverseMetric_congruence ηLorentzFour g J hη hg hJ hMet
  have hR := actual_Hermitian_covariance ηLorentzFour⁻¹ g⁻¹ J (selfDual e) (selfDual k) hInv
  have hA := actual_polarRealPoint_covariant ηLorentzFour g (complexReMatrix (selfDual e))
    (complexReMatrix P) (complexReMatrix (selfDual k)) (complexReMatrix Q) J hη hg hJ hMet
    (by rw [hP,actual_complexReMatrix_pull]) (by rw [hQ,actual_complexReMatrix_pull])
  rw [hA,←actual_Hermitian_normal_polarized e k,hP,hQ]
  exact hR

theorem actual_Hermitian_true_is_Maxwell
    (g F : Cov2) (x : SpaceTimeModel) (P : Two) (J : R4) (e : Electric)
    (hg : IsUnit (g x).det) (hJ : IsUnit J.det) (hMet : g x=J.transpose*ηLorentzFour*J)
    (hP : P=pullActualTwo (fun a i=>(J a i:ℂ)) (selfDual e))
    (hF : F x=complexReMatrix P) (b c : Ix) :
    sourcePair (fun i j=>((g x)⁻¹ : R4) i j) P P b c=2*emStress g F x b c := by
  have H := actual_Hermitian_true_polarized (g x) J P P e e hg hJ hMet hP hP
  rw [actual_polarRealPoint_same,←hF] at H
  have H' := congrArg (fun M : R4=>M b c) H
  simpa only [actual_sourcePairMatrix_read,Matrix.smul_apply,smul_eq_mul,emStressPointMatrix_is_actual] using H'

#print axioms actual_polarRealPoint_covariant
#print axioms actual_Hermitian_normal_polarized
#print axioms actual_Hermitian_true_polarized
#print axioms actual_Hermitian_true_is_Maxwell
end
end EMClassification.Tod3.StationaryTransform

