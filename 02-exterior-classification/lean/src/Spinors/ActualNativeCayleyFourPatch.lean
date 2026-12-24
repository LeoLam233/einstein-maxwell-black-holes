import integration_tod3.SpinActualNativeCayleyReadsFrame

/-! Four genuine Cayley charts cover SO(3), including half turns.
The transition centers are the identity and the three coordinate
half-turns, each read from an explicit unit quaternion on the actual
two-component Clifford representation. -/
namespace EMClassification.Tod3.SpinClifford
open PairedGeometry
open scoped BigOperators
noncomputable section

theorem actual_spin_native_rotate_as_matrix (q : NativeSpinQuaternion) (v : Tangent) :
    nativeSpinQRotate q v=(nativeSpinQMatrix q).mulVec v := by
  funext i
  fin_cases i <;>
    simp [nativeSpinQMatrix,nativeSpinQRotate,cross3,Matrix.mulVec,dotProduct,Matrix.one_apply] <;>
    spin_components

theorem actual_spin_quaternion_real_rotation_composes (q s : NativeSpinQuaternion) :
    nativeSpinQMatrix (nativeSpinQProduct q s)=nativeSpinQMatrix q*nativeSpinQMatrix s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeSpinQMatrix,nativeSpinQProduct,nativeSpinQRotate,cross3,
      Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] <;>
    spin_components

def actualSpinCoverCenter (k : Fin 4) : NativeSpinQuaternion :=
  ![(1,![(0:ℝ),0,0]),(0,![1,0,0]),(0,![0,1,0]),(0,![0,0,1])] k

def actualSpinCoverDiagSlots (k : Fin 4) : Tangent :=
  ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]] k

def actualSpinCoverDiagonal (k : Fin 4) : SpinRealMatrix :=
  Matrix.diagonal (actualSpinCoverDiagSlots k)

theorem actual_spin_Cayley_centers_are_real_lifts (k : Fin 4) :
    nativeSpinQNorm (actualSpinCoverCenter k)=1 ∧
      nativeSpinQMatrix (actualSpinCoverCenter k)=actualSpinCoverDiagonal k := by
  constructor
  · fin_cases k <;> norm_num [actualSpinCoverCenter,nativeSpinQNorm,dot]
  · ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [actualSpinCoverCenter,actualSpinCoverDiagonal,actualSpinCoverDiagSlots,
        nativeSpinQMatrix,nativeSpinQRotate,cross3,Matrix.one_apply,Matrix.diagonal_apply,dot,Matrix.vecHead,Matrix.vecTail]

theorem actual_spin_SO3_det_add_identity
    (R : SpinRealMatrix) (O : R.transpose*R=1) (D : R.det=1) :
    (R+1).det=2*(1+R 0 0+R 1 1+R 2 2) := by
  have ru : IsUnit R.det := by rw [D]; exact isUnit_one
  have I : R⁻¹=R.adjugate := by
    rw [Matrix.inv_def,D,Ring.inverse_eq_inv,inv_one,one_smul]
  have T : R.transpose=R⁻¹ := by
    calc
      _=R.transpose*(R*R⁻¹) := by rw [Matrix.mul_nonsing_inv _ ru,Matrix.mul_one]
      _=(R.transpose*R)*R⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _=_ := by rw [O,Matrix.one_mul]
  have A : R.adjugate=R.transpose := I.symm.trans T.symm
  have K (i : Ix3) : (R.updateRow i (Pi.single i 1)).det=R i i := by
    rw [←Matrix.adjugate_apply,A,Matrix.transpose_apply]
  have K0 := K 0
  have K1 := K 1
  have K2 := K 2
  rw [Matrix.det_fin_three] at D K0 K1 K2 ⊢
  simp only [Matrix.add_apply,Matrix.one_apply]
  norm_num [Matrix.updateRow_apply,Pi.single_apply] at K0 K1 K2 ⊢
  linear_combination D+K0+K1+K2

theorem actual_spin_any_oriented_frame_has_Cayley_patch
    (R : SpinRealMatrix) (O : R.transpose*R=1) (D : R.det=1) :
    ∃ k : Fin 4,IsUnit (actualSpinCoverDiagonal k*R+1).det := by
  have cl (k : Fin 4) := actual_spin_Cayley_centers_are_real_lifts k
  have P (k : Fin 4) : (actualSpinCoverDiagonal k).transpose*actualSpinCoverDiagonal k=1 := by
    rw [←(cl k).2,actual_c30r_spin_quaternion_matrix_real_frame,(cl k).1,one_pow,one_smul]
  have pd (k : Fin 4) : (actualSpinCoverDiagonal k).det=1 := by
    rw [←(cl k).2,actual_c30r_spin_quaternion_matrix_det,(cl k).1,one_pow]
  have PO (k : Fin 4) : (actualSpinCoverDiagonal k*R).transpose*(actualSpinCoverDiagonal k*R)=1 := by
    calc
      _=R.transpose*((actualSpinCoverDiagonal k).transpose*actualSpinCoverDiagonal k)*R := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _=_ := by rw [P k,Matrix.mul_one,O]
  have T (k : Fin 4) := actual_spin_SO3_det_add_identity (actualSpinCoverDiagonal k*R)
    (PO k) (by rw [Matrix.det_mul,pd k,D,one_mul])
  have t (k : Fin 4) (i : Ix3) : (actualSpinCoverDiagonal k*R) i i=
      actualSpinCoverDiagSlots k i*R i i := by
    simp [actualSpinCoverDiagonal,Matrix.diagonal_mul]
  by_contra H
  have Z (k : Fin 4) : 0 =
      2*(1+actualSpinCoverDiagSlots k 0*R 0 0+
        actualSpinCoverDiagSlots k 1*R 1 1+actualSpinCoverDiagSlots k 2*R 2 2) := by
    have p : ¬IsUnit (actualSpinCoverDiagonal k*R+1).det := fun H' => H ⟨k,H'⟩
    have d : (actualSpinCoverDiagonal k*R+1).det=0 := by
      by_contra Z'
      exact p (isUnit_iff_ne_zero.mpr Z')
    simpa only [d,t] using T k
  have Z0 := Z 0
  have Z1 := Z 1
  have Z2 := Z 2
  have Z3 := Z 3
  norm_num [actualSpinCoverDiagSlots] at Z0 Z1 Z2 Z3
  linarith only [Z0,Z1,Z2,Z3]

#print axioms actual_spin_quaternion_real_rotation_composes
#print axioms actual_spin_Cayley_centers_are_real_lifts
#print axioms actual_spin_SO3_det_add_identity
#print axioms actual_spin_any_oriented_frame_has_Cayley_patch
end
end EMClassification.Tod3.SpinClifford
