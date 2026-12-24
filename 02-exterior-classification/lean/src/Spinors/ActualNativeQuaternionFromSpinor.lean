import integration_tod3.SpinActualNativeEveryOrientedOverlap
import integration_tod3.SpinActualParallelSpinNorm

/-! A nonzero parallel two-component spinor determines an actual
parallel frame, avoiding a second parallel-transport existence
argument in C30R's static branch. This algebraic first layer
identifies the quaternion and its actual left connection
uniquely from the already solved spinor. -/
namespace EMClassification.Tod3.SpinClifford
open PairedGeometry
open scoped BigOperators
noncomputable section

def nativeSpinReference : Spin := ![1,0]

def actualNativeQuaternionOfSpin (z : Spin) : NativeSpinQuaternion :=
  ((z 0).re, ![(z 1).im,-(z 1).re,(z 0).im])

def actualNativeSpinConnectionQuaternion (a : Tangent) : NativeSpinQuaternion :=
  (0, ![-a 2/2,a 1/2,-a 0/2])

theorem actual_native_spin_quaternion_reads_reference (q : NativeSpinQuaternion) :
    actualNativeQuaternionOfSpin (nativeSpinQAction q nativeSpinReference)=q := by
  apply Prod.ext
  · simp only [actualNativeQuaternionOfSpin,nativeSpinQAction,nativeSpinReference]
    spin_components
  · funext i
    fin_cases i <;>
      simp only [actualNativeQuaternionOfSpin,nativeSpinQAction,nativeSpinReference] <;>
      spin_components

theorem actual_native_reference_spin_reads_quaternion (z : Spin) :
    nativeSpinQAction (actualNativeQuaternionOfSpin z) nativeSpinReference=z := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [actualNativeQuaternionOfSpin,nativeSpinQAction,nativeSpinReference] <;>
    spin_components

theorem actual_native_quaternion_norm_same_spin (z : Spin) :
    nativeSpinQNorm (actualNativeQuaternionOfSpin z)=sqSpin z := by
  unfold nativeSpinQNorm actualNativeQuaternionOfSpin
  spin_components

theorem actual_native_quaternion_left_action_same_spin (q : NativeSpinQuaternion) (z : Spin) :
    actualNativeQuaternionOfSpin (nativeSpinQAction q z)=
      nativeSpinQProduct q (actualNativeQuaternionOfSpin z) := by
  have E := actual_c30r_spin_quaternion_compose q (actualNativeQuaternionOfSpin z) nativeSpinReference
  rw [actual_native_reference_spin_reads_quaternion] at E
  exact (congrArg actualNativeQuaternionOfSpin E).trans
    (actual_native_spin_quaternion_reads_reference _)

theorem actual_native_spin_connection_quaternion_action (a : Tangent) (z : Spin) :
    nativeSpinQAction (actualNativeSpinConnectionQuaternion a) z=writtenSpinConnection a z := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [actualNativeSpinConnectionQuaternion,nativeSpinQAction,writtenSpinConnection] <;>
    spin_components

theorem actual_native_spin_quaternion_connection_reads
    (a : Tangent) (z : Spin) :
    actualNativeQuaternionOfSpin (writtenSpinConnection a z)=
      nativeSpinQProduct (actualNativeSpinConnectionQuaternion a) (actualNativeQuaternionOfSpin z) := by
  rw [←actual_native_spin_connection_quaternion_action]
  exact actual_native_quaternion_left_action_same_spin _ _

theorem actual_native_spinquaternion_real_matrix_time_linearization
    (q dq : NativeSpinQuaternion) (i j : Ix3) :
    let b := (1:SpinRealMatrix)
    let dR := 2*(q.1*dq.1-dot q.2 dq.2)*b i j+
      2*(dq.2 i*q.2 j+q.2 i*dq.2 j)-2*dq.1*(cross3 q.2 (fun a=>b a j)) i-
        2*q.1*(cross3 dq.2 (fun a=>b a j)) i
    nativeSpinQMatrix (q + dq) i j=
      nativeSpinQMatrix q i j+dR+nativeSpinQMatrix dq i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;>
    simp [nativeSpinQMatrix,nativeSpinQRotate,Matrix.one_apply,cross3] <;>
    spin_components

#print axioms actual_native_spin_quaternion_reads_reference
#print axioms actual_native_quaternion_norm_same_spin
#print axioms actual_native_spin_quaternion_connection_reads
#print axioms actual_native_spinquaternion_real_matrix_time_linearization
end
end EMClassification.Tod3.SpinClifford

