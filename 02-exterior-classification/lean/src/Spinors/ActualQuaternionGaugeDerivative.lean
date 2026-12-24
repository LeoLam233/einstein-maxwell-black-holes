import integration_tod3.SpinActualNativeParallelSpinCoframe
import integration_tod3.SpinActualMarkedPreliftCorrection

/-! Faithfulness of the infinitesimal Spin(3) rotation at any real
unit quaternion. The derivative of the physical frame transition
recovers the unique derivative of its actual smooth spin lift. -/
namespace EMClassification.Tod3.SpinClifford
open PairedGeometry
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

def actualNativeQuaternionTangent (q d : NativeSpinQuaternion) : Prop :=
  q.1*d.1+dot q.2 d.2=0

theorem actual_native_spin_delta_add (q d e : NativeSpinQuaternion) :
    actualNativeSpinQMatrixDelta q (d+e)=actualNativeSpinQMatrixDelta q d+actualNativeSpinQMatrixDelta q e := by
  ext i j
  change actualNativeSpinQMatrixDelta q (d+e) i j=
    actualNativeSpinQMatrixDelta q d i j+actualNativeSpinQMatrixDelta q e i j
  fin_cases i <;> fin_cases j <;>
    simp [actualNativeSpinQMatrixDelta,cross3,Matrix.one_apply] <;> (first | spin_components | ring)

theorem actual_native_spin_delta_neg (q d : NativeSpinQuaternion) :
    actualNativeSpinQMatrixDelta q (-d)= -actualNativeSpinQMatrixDelta q d := by
  ext i j
  change actualNativeSpinQMatrixDelta q (-d) i j= -actualNativeSpinQMatrixDelta q d i j
  fin_cases i <;> fin_cases j <;>
    simp [actualNativeSpinQMatrixDelta,cross3,Matrix.one_apply] <;> (first | spin_components | ring)

theorem actual_native_spin_delta_sub (q d e : NativeSpinQuaternion) :
    actualNativeSpinQMatrixDelta q (d-e)=actualNativeSpinQMatrixDelta q d-actualNativeSpinQMatrixDelta q e := by
  rw [sub_eq_add_neg,actual_native_spin_delta_add,actual_native_spin_delta_neg,←sub_eq_add_neg]

theorem actual_native_spin_quaternion_left_infinitesimal
    (q : NativeSpinQuaternion) (a : Tangent) :
    actualNativeSpinQMatrixDelta q (nativeSpinQProduct (actualNativeSpinConnectionQuaternion a) q)=
      actualNativeRotationConnectionMatrix a*nativeSpinQMatrix q := by
  have C := actual_native_spin_rotation_parallel_logarithmic_jet q a
  rw [actual_native_spin_delta_neg] at C
  exact neg_injective C

theorem actual_native_spin_quaternion_right_infinitesimal
    (q : NativeSpinQuaternion) (a : Tangent) :
    actualNativeSpinQMatrixDelta q (nativeSpinQProduct q (actualNativeSpinConnectionQuaternion a))=
      nativeSpinQMatrix q*actualNativeRotationConnectionMatrix a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualNativeSpinQMatrixDelta,actualNativeSpinConnectionQuaternion,
      actualNativeRotationConnectionMatrix,nativeSpinQProduct,nativeSpinQMatrix,nativeSpinQRotate,cross3,
      Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] <;> spin_components

theorem actual_native_spin_quaternion_tangent_sub {q a b : NativeSpinQuaternion}
    (ha : actualNativeQuaternionTangent q a) (hb : actualNativeQuaternionTangent q b) :
    actualNativeQuaternionTangent q (a-b) := by
  unfold actualNativeQuaternionTangent at *
  simp only [Prod.fst_sub,Prod.snd_sub]
  have H : q.1*(a.1-b.1)+dot q.2 (a.2-b.2)=
    (q.1*a.1+dot q.2 a.2)-(q.1*b.1+dot q.2 b.2) := by spin_components
  rw [H,ha,hb,sub_zero]

theorem actual_native_spin_quaternion_infinitesimal_tangent (q : NativeSpinQuaternion) (a : Tangent) :
    actualNativeQuaternionTangent q (nativeSpinQProduct (actualNativeSpinConnectionQuaternion a) q) ∧
      actualNativeQuaternionTangent q (nativeSpinQProduct q (actualNativeSpinConnectionQuaternion a)) := by
  constructor <;>
    simp only [actualNativeQuaternionTangent,nativeSpinQProduct,actualNativeSpinConnectionQuaternion,
      cross3] <;> spin_components

theorem actual_native_spin_every_tangent_is_left_connection (q d : NativeSpinQuaternion)
    (qU : nativeSpinQNorm q=1) (dt : actualNativeQuaternionTangent q d) :
    ∃ a : Tangent,d=nativeSpinQProduct (actualNativeSpinConnectionQuaternion a) q := by
  let t := nativeSpinQProduct d (nativeSpinQConj q)
  have zero : t.1=0 := by
    have E : t.1=q.1*d.1+dot q.2 d.2 := by
      unfold t nativeSpinQProduct nativeSpinQConj
      spin_components
    exact E.trans dt
  let a : Tangent := ![-(2*t.2 2),2*t.2 1,-(2*t.2 0)]
  have RA : actualNativeSpinConnectionQuaternion a=t := by
    apply Prod.ext
    · exact zero.symm
    · funext j
      fin_cases j <;> simp [actualNativeSpinConnectionQuaternion,a]
  refine ⟨a,?_⟩
  rw [RA,show t=nativeSpinQProduct d (nativeSpinQConj q) from rfl,actual_spin_quaternion_product_assoc,
    (actual_native_spin_quaternion_action_unit_inverse q qU).2,(actual_native_spin_quaternion_unit_identity d).2]

theorem actual_native_spin_delta_injective_on_unit_tangent (q d e : NativeSpinQuaternion)
    (hq : nativeSpinQNorm q=1)
    (hd : actualNativeQuaternionTangent q d) (he : actualNativeQuaternionTangent q e)
    (h : actualNativeSpinQMatrixDelta q d=actualNativeSpinQMatrixDelta q e) :
    d=e := by
  obtain ⟨a,ae⟩ := actual_native_spin_every_tangent_is_left_connection q (d-e) hq
    (actual_native_spin_quaternion_tangent_sub hd he)
  have v : actualNativeRotationConnectionMatrix a*nativeSpinQMatrix q=0 := by
    rw [←actual_native_spin_quaternion_left_infinitesimal,←ae,actual_native_spin_delta_sub,h,sub_self]
  have D : IsUnit (nativeSpinQMatrix q).det := by rw [actual_c30r_spin_quaternion_matrix_det,hq,one_pow]; exact isUnit_one
  have H := congrArg (fun P : SpinRealMatrix=>P*(nativeSpinQMatrix q)⁻¹) v
  have M : actualNativeRotationConnectionMatrix a=0 := by
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ D,Matrix.mul_one,Matrix.zero_mul] using H
  have A : a=0 := by
    funext i
    fin_cases i
    · exact congrArg (fun P : SpinRealMatrix=>P 1 0) M
    · exact congrArg (fun P : SpinRealMatrix=>P 2 0) M
    · exact congrArg (fun P : SpinRealMatrix=>P 2 1) M
  apply sub_eq_zero.mp
  rw [ae,A]
  apply Prod.ext
  · simp [nativeSpinQProduct,actualNativeSpinConnectionQuaternion,dot]
  · funext j
    fin_cases j <;> simp [nativeSpinQProduct,actualNativeSpinConnectionQuaternion,cross3]

theorem actual_native_spin_lift_derivative_from_real_connection (q D : NativeSpinQuaternion)
    (qU : nativeSpinQNorm q=1) (dU : actualNativeQuaternionTangent q D)
    (b c : Tangent)
    (h : actualNativeSpinQMatrixDelta q D=
      nativeSpinQMatrix q*actualNativeRotationConnectionMatrix b-
        actualNativeRotationConnectionMatrix c*nativeSpinQMatrix q) :
    D=nativeSpinQProduct q (actualNativeSpinConnectionQuaternion b)-
      nativeSpinQProduct (actualNativeSpinConnectionQuaternion c) q := by
  apply actual_native_spin_delta_injective_on_unit_tangent q _ _ qU dU
  · exact actual_native_spin_quaternion_tangent_sub
      (actual_native_spin_quaternion_infinitesimal_tangent q b).2
      (actual_native_spin_quaternion_infinitesimal_tangent q c).1
  · rw [h,actual_native_spin_delta_sub,actual_native_spin_quaternion_right_infinitesimal,
      actual_native_spin_quaternion_left_infinitesimal]

#print axioms actual_native_spin_quaternion_left_infinitesimal
#print axioms actual_native_spin_quaternion_right_infinitesimal
#print axioms actual_native_spin_every_tangent_is_left_connection
#print axioms actual_native_spin_delta_injective_on_unit_tangent
#print axioms actual_native_spin_lift_derivative_from_real_connection
end
end EMClassification.Tod3.SpinClifford