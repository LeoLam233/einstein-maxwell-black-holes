import integration_tod3.SpinActualNativeAsymptoticFrame
import integration_tod3.PairedFluxChartSquares

/-! The actual Spin(3) rotation on the same C30R complex spinor
matrices. This is the finite-dimensional local transition law used
to compare physical normal charts, not an assumed spin frame
isomorphism. The global spin bundle still requires Čech gluing. -/
namespace EMClassification.Tod3.SpinClifford
open PairedGeometry
open scoped BigOperators
noncomputable section

abbrev NativeSpinQuaternion := ℝ×Tangent

def nativeSpinQNorm (q : NativeSpinQuaternion) : ℝ := (q.1)^2+dot q.2 q.2
def nativeSpinQConj (q : NativeSpinQuaternion) : NativeSpinQuaternion := (q.1,-q.2)
def nativeSpinQProduct (q s : NativeSpinQuaternion) : NativeSpinQuaternion :=
  (q.1*s.1-dot q.2 s.2,q.1 • s.2+s.1 • q.2-cross3 q.2 s.2)

def nativeSpinQAction (q : NativeSpinQuaternion) (z : Spin) : Spin :=
  (q.1:ℂ) • z+clV q.2 z

def nativeSpinQRotate (q : NativeSpinQuaternion) (v : Tangent) : Tangent :=
  ((q.1)^2-dot q.2 q.2) • v+(2*dot q.2 v) • q.2-(2*q.1) • cross3 q.2 v

def nativeSpinQMatrix (q : NativeSpinQuaternion) : SpinRealMatrix :=
  fun a b=>nativeSpinQRotate q (fun k=>(1:SpinRealMatrix) k b) a

theorem actual_c30r_spin_quaternion_compose (q s : NativeSpinQuaternion) (z : Spin) :
    nativeSpinQAction q (nativeSpinQAction s z)=nativeSpinQAction (nativeSpinQProduct q s) z := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp only [nativeSpinQAction,nativeSpinQProduct,cross3] <;>
    spin_components

theorem actual_c30r_spin_quaternion_norm (q : NativeSpinQuaternion) (z : Spin) :
    sqSpin (nativeSpinQAction q z)=nativeSpinQNorm q*sqSpin z := by
  unfold nativeSpinQAction nativeSpinQNorm
  spin_components

theorem actual_c30r_spin_quaternion_rotation_intertwines
    (q : NativeSpinQuaternion) (v : Tangent) (z : Spin) :
    nativeSpinQAction q (clV v (nativeSpinQAction (nativeSpinQConj q) z))=
      clV (nativeSpinQRotate q v) z := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp only [nativeSpinQAction,nativeSpinQConj,nativeSpinQRotate,cross3,pow_two] <;>
    spin_components

theorem actual_c30r_spin_quaternion_inverse_action
    (q : NativeSpinQuaternion) (N : nativeSpinQNorm q=1) (z : Spin) :
    nativeSpinQAction q (nativeSpinQAction (nativeSpinQConj q) z)=z ∧
      nativeSpinQAction (nativeSpinQConj q) (nativeSpinQAction q z)=z := by
  have A : nativeSpinQProduct q (nativeSpinQConj q)=(nativeSpinQNorm q,0) := by
    apply Prod.ext
    · simp only [nativeSpinQProduct,nativeSpinQConj,nativeSpinQNorm]
      spin_components
    · funext i
      fin_cases i <;>
        simp only [nativeSpinQProduct,nativeSpinQConj,cross3] <;> spin_components
  have B : nativeSpinQProduct (nativeSpinQConj q) q=(nativeSpinQNorm q,0) := by
    apply Prod.ext
    · simp only [nativeSpinQProduct,nativeSpinQConj,nativeSpinQNorm]
      spin_components
    · funext i
      fin_cases i <;>
        simp only [nativeSpinQProduct,nativeSpinQConj,cross3] <;> spin_components
  constructor
  · rw [actual_c30r_spin_quaternion_compose,A,N]
    simp [nativeSpinQAction,clV]
  · rw [actual_c30r_spin_quaternion_compose,B,N]
    simp [nativeSpinQAction,clV]

theorem actual_c30r_spin_quaternion_matrix_real_frame (q : NativeSpinQuaternion) :
    (nativeSpinQMatrix q).transpose*nativeSpinQMatrix q=
      (nativeSpinQNorm q)^2 • (1:SpinRealMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeSpinQMatrix,nativeSpinQRotate,nativeSpinQNorm,cross3,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
      spin_components

theorem actual_c30r_spin_quaternion_matrix_det (q : NativeSpinQuaternion) :
    (nativeSpinQMatrix q).det=(nativeSpinQNorm q)^3 := by
  rw [Matrix.det_fin_three]
  simp [nativeSpinQMatrix,nativeSpinQRotate,nativeSpinQNorm,cross3,Matrix.one_apply]
  spin_components

#print axioms actual_c30r_spin_quaternion_compose
#print axioms actual_c30r_spin_quaternion_rotation_intertwines
#print axioms actual_c30r_spin_quaternion_inverse_action
#print axioms actual_c30r_spin_quaternion_matrix_real_frame
#print axioms actual_c30r_spin_quaternion_matrix_det
end
end EMClassification.Tod3.SpinClifford
