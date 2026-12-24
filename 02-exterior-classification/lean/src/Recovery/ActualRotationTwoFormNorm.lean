import integration_tod3.SpinActualSpatialChartScalar
import integration_tod3.RecoveryRoundHessian
import integration_tod3.SpinActualNativeConformalGamma
import TOD4_HORIZONTAL_GAUSS_CONTORSION_R2

/-! The true squared norm of ½d(X-flat of the conformal
metric) is a covariant scalar. No independent Hodge sign
is chosen in this norm; all original h-frame signs remain
in the alternating form read by the physical data. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

def actualRecoveryTwoFormNormSquared (g B : SpinRealMatrix) : ℝ :=
  Matrix.trace (g⁻¹*(B*g⁻¹*B.transpose))/2

theorem actual_spatial_metric_inverse_congruence
    (g J : SpinRealMatrix) (u : IsUnit J.det) (d : IsUnit g.det) :
    J*(J.transpose*g*J)⁻¹*J.transpose=g⁻¹ := by
  let G := J.transpose*g*J
  let R := J⁻¹*g⁻¹*(J.transpose)⁻¹
  have Ut : IsUnit J.transpose.det := by simpa only [Matrix.det_transpose] using u
  have JR : J*J⁻¹=1 := Matrix.mul_nonsing_inv _ u
  have Lt : J.transpose*(J.transpose)⁻¹=1 := Matrix.mul_nonsing_inv _ Ut
  have Rt : (J.transpose)⁻¹*J.transpose=1 := Matrix.nonsing_inv_mul _ Ut
  have H : IsUnit G.det := by
    unfold G
    rw [Matrix.det_mul,Matrix.det_mul]
    exact (Ut.mul d).mul u
  have Hop : G*R=1 := calc
    _=J.transpose*g*(J*J⁻¹)*g⁻¹*(J.transpose)⁻¹ := by unfold G R; noncomm_ring
    _=J.transpose*(g*g⁻¹)*(J.transpose)⁻¹ := by rw [JR,mul_one,mul_assoc J.transpose]
    _=1 := by rw [Matrix.mul_nonsing_inv _ d,mul_one,Lt]
  have inv : G⁻¹=R := calc
    _=G⁻¹*(G*R) := by rw [Hop,mul_one]
    _=R := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ H,one_mul]
  change J*G⁻¹*J.transpose=g⁻¹
  rw [inv]
  unfold R
  calc
    _=(J*J⁻¹)*g⁻¹*((J.transpose)⁻¹*J.transpose) := by noncomm_ring
    _=_ := by rw [JR,Rt,one_mul,mul_one]

theorem actual_recovery_TwoForm_norm_is_same_under_metric_and_form_pull
    (g B J : SpinRealMatrix) (u : IsUnit J.det) (d : IsUnit g.det) :
    actualRecoveryTwoFormNormSquared (J.transpose*g*J) (J.transpose*B*J)=
      actualRecoveryTwoFormNormSquared g B := by
  let g' := J.transpose*g*J
  let B' := J.transpose*B*J
  have E : B'*g'⁻¹*B'.transpose=J.transpose*(B*g⁻¹*B.transpose)*J := by
    unfold B'
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _=J.transpose*B*(J*g'⁻¹*J.transpose)*B.transpose*J := by noncomm_ring
      _=_ := by rw [actual_spatial_metric_inverse_congruence g J u d]; noncomm_ring
  change Matrix.trace (g'⁻¹*(B'*g'⁻¹*B'.transpose))/2=_
  rw [E,actual_spatial_ricci_scalar_contraction_of_metric_pull g J _ u d]
  rfl

theorem actual_recovery_TwoForm_norm_joint_conformal_scale
    (g B : SpinRealMatrix) (l : ℝ) (l0 : l≠0) (d : IsUnit g.det) (d' : IsUnit (l^2 • g).det) :
    actualRecoveryTwoFormNormSquared (l^2 • g) (l^2 • B)=actualRecoveryTwoFormNormSquared g B := by
  unfold actualRecoveryTwoFormNormSquared
  rw [native_spin_scaled_metric_inverse g l l0 d d',Matrix.transpose_smul]
  have L0 := pow_ne_zero 2 l0
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  rw [inv_mul_cancel₀ L0,mul_one,mul_inv_cancel₀ L0,one_mul]
  
theorem actual_recovery_orthonormal_rotation_two_form_norm
    (b : ℝ) (E X : Tangent) (perp : dot3 E X=0) :
    actualRecoveryTwoFormNormSquared (1:SpinRealMatrix)
      (b • (horizontalCurvatureMatrix E : SpinRealMatrix)+
        (fun i j=>E i*X j-X i*E j))=(b^2+sq3 X)*sq3 E := by
  let K : Tangent := b • E+cross3 E X
  have form : (b • (horizontalCurvatureMatrix E : SpinRealMatrix)+
      (fun i j=>E i*X j-X i*E j))=(horizontalCurvatureMatrix K : SpinRealMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [horizontalCurvatureMatrix,K,cross3,Matrix.vecHead,Matrix.vecTail,smul_eq_mul] <;> ring
  have N (v : Tangent) :
      actualRecoveryTwoFormNormSquared (1:SpinRealMatrix) (horizontalCurvatureMatrix v)=sq3 v := by
    have I : (1:SpinRealMatrix)⁻¹=1 := by
      simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
    let T : SpinRealMatrix := horizontalCurvatureMatrix v
    change Matrix.trace ((1:SpinRealMatrix)⁻¹*(T*(1:SpinRealMatrix)⁻¹*T.transpose))/2=sq3 v
    rw [I,mul_one,one_mul]
    change (∑ i : Ix3,(T*T.transpose) i i)/2=_
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    norm_num [T,horizontalCurvatureMatrix,Fin.sum_univ_succ,sq3,dot3]
    ring
  rw [form,N]
  exact rotation_form_norm_on_horizontal E X b perp

#print axioms actual_spatial_metric_inverse_congruence
#print axioms actual_recovery_TwoForm_norm_is_same_under_metric_and_form_pull
#print axioms actual_recovery_TwoForm_norm_joint_conformal_scale
#print axioms actual_recovery_orthonormal_rotation_two_form_norm
end
end EMClassification.Tod3.Recovery