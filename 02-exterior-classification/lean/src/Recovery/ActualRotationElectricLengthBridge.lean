import integration_tod3.RecoveryActualConformalKillingCovector
import integration_tod3.RecoveryActualElectricLengthHessianSameField

/-! The C30R rotation identity now reads the norm of the
same original electric one-form in the original chart.
The Cholesky frame is the physical h-frame at this point;
conformal rescaling introduces no extra scalar freedom. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17000000

theorem actual_recovery_same_covector_wedge_is_natural
    (J : SpinRealMatrix) (e p : Tangent) :
    J.transpose*actualRecoveryCovectorWedge e p*J=
      actualRecoveryCovectorWedge (J.transpose.mulVec e) (J.transpose.mulVec p) := by
  ext i j
  change (J.transpose*actualRecoveryCovectorWedge e p*J) i j=
    J.transpose.mulVec e i*J.transpose.mulVec p j-J.transpose.mulVec e j*J.transpose.mulVec p i
  simp only [Matrix.mul_apply,Matrix.transpose_apply,actualRecoveryCovectorWedge,Matrix.mulVec,dotProduct]
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero]
  ring

theorem actual_recovery_electric_norm_is_same_h_read_in_orthonormal_frame
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (S : ∀ i j,h x i j=h x j i) (P : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    let J := actualSpinFrame (h x)
    let E := J.transpose.mulVec (actualRecoveryLogDifferentialAxis u x)
    actualRecoveryElectricNormSquared h u x=sq3 E := by
  intro J E
  let e := actualRecoveryLogDifferentialAxis u x
  have inv : (h x)⁻¹=J*J.transpose := actual_native_spin_h_inverse_same_frame (h x) S P
  change (∑ a : Ix3,∑ b : Ix3,((h x)⁻¹) a b*(e a*e b))=
    sq3 (J.transpose.mulVec e)
  rw [inv]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,sq3,dot3]
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero]
  ring

theorem actual_recovery_conformal_rotation_norm_is_same_electric_length
    (h : SpatialCov2) (u : SpaceModel→ℝ) (q : SpaceModel→Tangent) (x : SpaceModel)
    (b C₀ : ℝ) (U : DifferentiableAt ℝ u x)
    (Q : ∀ a,DifferentiableAt ℝ (fun y=>q y a) x)
    (S : ∀ i j,h x i j=h x j i) (P : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (J0 : let J := actualSpinFrame (h x)
      let E := J.transpose.mulVec (actualRecoveryLogDifferentialAxis u x)
      J.transpose*actualRecoveryRotationHalfExterior q x*J=
        b • (horizontalCurvatureMatrix E : SpinRealMatrix))
    (C : b^2+sq3 ((actualSpinFrame (h x)).transpose.mulVec (q x))=C₀)
    (Tang : dot3 ((actualSpinFrame (h x)).transpose.mulVec (actualRecoveryLogDifferentialAxis u x))
      ((actualSpinFrame (h x)).transpose.mulVec (q x))=0) :
    actualRecoveryTwoFormNormSquared (actualRecoveryMetric h u x)
      (actualRecoveryRotationHalfExterior (actualRecoveryConformalCovector u q) x)=
        C₀*actualRecoveryElectricNormSquared h u x := by
  let J := actualSpinFrame (h x)
  let e := actualRecoveryLogDifferentialAxis u x
  let E := J.transpose.mulVec e
  let X := J.transpose.mulVec (q x)
  let l := Real.exp (u x)
  let A := actualRecoveryRotationHalfExterior q x+actualRecoveryCovectorWedge e (q x)
  have L : Real.exp (2*u x)=l^2 := by unfold l; rw [two_mul,Real.exp_add,pow_two]
  have l0 : 0<l := Real.exp_pos _
  have hU := actual_native_spin_h_det_unit (h x) S P
  have CPos := actual_native_spin_conformal_metric_positive (h x) l l0 P
  have gU := actual_native_spin_h_det_unit (l^2 • h x)
    (fun a b=>by change l^2*h x a b=l^2*h x b a; rw [S a b]) CPos
  have Jm : J.transpose*h x*J=1 := (actual_spin_dual_frame_reads_metric (h x) S P).2
  have Ju : IsUnit J.det := by
    have E := congrArg Matrix.det (actual_spin_coframe_dual_exact (h x) S P).2
    change (J*actualSpinCoframe (h x)).det=(1:SpinRealMatrix).det at E
    rw [Matrix.det_mul,Matrix.det_one] at E
    exact ⟨⟨J.det,(actualSpinCoframe (h x)).det,E,(mul_comm _ _).trans E⟩,rfl⟩
  let B : SpinRealMatrix := fun i j=>b*horizontalCurvatureMatrix E i j
  have J0' : J.transpose*actualRecoveryRotationHalfExterior q x*J=B := J0
  have form : J.transpose*A*J=B+actualRecoveryCovectorWedge E X := by
    unfold A
    rw [Matrix.mul_add,Matrix.add_mul,J0',actual_recovery_same_covector_wedge_is_natural]
  rw [actual_recovery_conformal_half_rotation_same_covector u q x U Q,L]
  change actualRecoveryTwoFormNormSquared (l^2 • h x) (l^2 • A)=_
  rw [actual_recovery_TwoForm_norm_joint_conformal_scale (h x) A l l0.ne' hU gU,
    ←actual_recovery_TwoForm_norm_is_same_under_metric_and_form_pull (h x) A J Ju hU,Jm,form]
  let W : SpinRealMatrix := fun i j=>E i*X j-X i*E j
  have W' : actualRecoveryCovectorWedge E X=W := by
    ext i j
    unfold actualRecoveryCovectorWedge W
    ring
  have N : actualRecoveryTwoFormNormSquared 1 (B+W)=(b^2+sq3 X)*sq3 E :=
    actual_recovery_orthonormal_rotation_two_form_norm b E X Tang
  rw [W',N,show b^2+sq3 X=C₀ from C,
    actual_recovery_electric_norm_is_same_h_read_in_orthonormal_frame h u x S P]

#print axioms actual_recovery_same_covector_wedge_is_natural
#print axioms actual_recovery_electric_norm_is_same_h_read_in_orthonormal_frame
#print axioms actual_recovery_conformal_rotation_norm_is_same_electric_length
end
end EMClassification.Tod3.Recovery