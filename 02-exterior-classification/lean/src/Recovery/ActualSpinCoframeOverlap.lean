import integration_tod3.SpinActualNativeQuaternionFromSpinor
import integration_tod3.SpinActualSpatialVolumeOverlap

/-! Transition for the actual coframe encoded by a spinor. The rotation
comes from the original metric pullback and the actual chart Jacobian;
the resulting three individual rows are invariant covectors. -/
namespace EMClassification.Tod3.SpinClifford
open PairedGeometry
open scoped BigOperators
noncomputable section

theorem actual_native_spatial_frame_overlap_rotation
    (P Q J : SpinRealMatrix)
    (gPull : Q.transpose*Q=J.transpose*(P.transpose*P)*J)
    (hp : 0<P.det) (hq : 0<Q.det) (hj : 0<J.det) :
    let R := P*J*Q⁻¹
    R.transpose*R=1 ∧ R.det=1 ∧ P*J=R*Q := by
  dsimp only
  let R := P*J*Q⁻¹
  have U : IsUnit Q.det := isUnit_iff_ne_zero.mpr hq.ne'
  have RQ : P*J=R*Q := by
    symm
    change ((P*J)*Q⁻¹)*Q=P*J
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ U,Matrix.mul_one]
  have QR : R.transpose*R=1 := by
    have T : R.transpose*R= (Q⁻¹).transpose*(J.transpose*(P.transpose*P)*J)*Q⁻¹ := by
      change (P*J*Q⁻¹).transpose*(P*J*Q⁻¹)=_
      simp only [Matrix.transpose_mul]
      noncomm_ring
    rw [T,←gPull]
    calc
      _ = (Q*Q⁻¹).transpose*(Q*Q⁻¹) := by rw [Matrix.transpose_mul]; noncomm_ring
      _ = _ := by rw [Matrix.mul_nonsing_inv _ U,Matrix.transpose_one,Matrix.one_mul]
  have d : 0<R.det := by
    have E := congrArg Matrix.det RQ
    rw [Matrix.det_mul,Matrix.det_mul] at E
    by_contra! H
    have N := mul_nonneg (neg_nonneg.mpr H) hq.le
    linarith only [E,N,mul_pos hp hj]
  have sq : R.det*R.det=1 := by
    have E := congrArg Matrix.det QR
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at E
    exact E
  have H : (R.det-1)*(R.det+1)=0 := by nlinarith only [sq]
  have D : R.det=1 := by
    rcases mul_eq_zero.mp H with k | k <;> linarith only [d,k]
  exact ⟨QR,D,RQ⟩

theorem actual_native_spin_encoded_coframe_transition
    (P Q J : SpinRealMatrix) (s : NativeSpinQuaternion)
    (u v : Spin) (spin : u=nativeSpinQAction s v)
    (norm : nativeSpinQNorm s=1)
    (frame : P*J=nativeSpinQMatrix s*Q) :
    ((nativeSpinQMatrix (actualNativeQuaternionOfSpin u)).transpose*P)*J=
      (nativeSpinQMatrix (actualNativeQuaternionOfSpin v)).transpose*Q := by
  have ortho : (nativeSpinQMatrix s).transpose*nativeSpinQMatrix s=1 := by
    rw [actual_c30r_spin_quaternion_matrix_real_frame,norm,one_pow,one_smul]
  rw [spin,actual_native_quaternion_left_action_same_spin,
    actual_spin_quaternion_real_rotation_composes,Matrix.transpose_mul,Matrix.mul_assoc _ P J,frame]
  calc
    _=(nativeSpinQMatrix (actualNativeQuaternionOfSpin v)).transpose*
      ((nativeSpinQMatrix s).transpose*nativeSpinQMatrix s)*Q := by noncomm_ring
    _=_ := by rw [ortho,Matrix.mul_one]

/-- An actual covector row on a target coordinate change is pulled by
its Frechet derivative, not by a separately prescribed matrix. -/
theorem actual_native_spin_encoded_coframe_row_pulls
    (P Q : SpinRealMatrix) (s : NativeSpinQuaternion) (u v : Spin)
    (F : SpaceModel→SpaceModel) (x : SpaceModel)
    (spin : u=nativeSpinQAction s v) (norm : nativeSpinQNorm s=1)
    (frame : P*actualSpatialTransferMatrix (fderiv ℝ F x)=nativeSpinQMatrix s*Q)
    (a : Ix3) (w : SpaceModel) :
    (∑ i : Ix3,((nativeSpinQMatrix (actualNativeQuaternionOfSpin u)).transpose*P) a i*
       fderiv ℝ F x w i)=
      ∑ j : Ix3,((nativeSpinQMatrix (actualNativeQuaternionOfSpin v)).transpose*Q) a j*w j := by
  let J := actualSpatialTransferMatrix (fderiv ℝ F x)
  let A := (nativeSpinQMatrix (actualNativeQuaternionOfSpin u)).transpose*P
  let B := (nativeSpinQMatrix (actualNativeQuaternionOfSpin v)).transpose*Q
  have T : A*J=B := actual_native_spin_encoded_coframe_transition P Q J s u v spin norm frame
  have h (i : Ix3) : fderiv ℝ F x w i=∑ j : Ix3,J i j*w j :=
    (congrFun (actual_spatial_transfer_vector (fderiv ℝ F x) w) i).symm
  change (∑ i : Ix3,A a i*fderiv ℝ F x w i)=∑ j : Ix3,B a j*w j
  simp only [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←T,Matrix.mul_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _=>by ring)

#print axioms actual_native_spatial_frame_overlap_rotation
#print axioms actual_native_spin_encoded_coframe_transition
#print axioms actual_native_spin_encoded_coframe_row_pulls
end
end EMClassification.Tod3.SpinClifford
