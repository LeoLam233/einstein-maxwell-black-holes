import integration_tod3.SpinActualNativeQuaternionJets
import integration_tod3.SpinActualSphericalSignCover

/-! A true comparison sign of actual quaternion lifts, including all
half turns. The spin double cover kernel is computed in the original
Clifford representation, and the resulting transition sign is local. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter PairedGeometry
open scoped Topology BigOperators
noncomputable section

def actualSpinQOne : NativeSpinQuaternion := (1,0)

theorem actual_native_quaternion_conj_norm (q : NativeSpinQuaternion) :
    nativeSpinQNorm (nativeSpinQConj q)=nativeSpinQNorm q := by
  unfold nativeSpinQNorm nativeSpinQConj
  spin_components

theorem actual_native_quaternion_prod_conj (q : NativeSpinQuaternion) :
    nativeSpinQProduct q (nativeSpinQConj q)=(nativeSpinQNorm q,0) := by
  apply Prod.ext
  · simp only [nativeSpinQProduct,nativeSpinQConj,nativeSpinQNorm]
    spin_components
  · funext i
    fin_cases i <;> simp only [nativeSpinQProduct,nativeSpinQConj,cross3] <;> spin_components

theorem actual_native_quaternion_matrix_one : nativeSpinQMatrix actualSpinQOne=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeSpinQMatrix,nativeSpinQRotate,actualSpinQOne,cross3,Matrix.one_apply,dot]

theorem actual_native_quaternion_kernel_sign (q : NativeSpinQuaternion)
    (N : nativeSpinQNorm q=1) (R : nativeSpinQMatrix q=1) :
    q=actualSpinQOne ∨ q= -actualSpinQOne := by
  have d (a : Ix3) : nativeSpinQMatrix q a a=1 := by rw [R,Matrix.one_apply_eq]
  have D : (nativeSpinQMatrix q 0 0+nativeSpinQMatrix q 1 1+nativeSpinQMatrix q 2 2)=
      3*q.1^2-dot q.2 q.2 := by
    simp [nativeSpinQMatrix,nativeSpinQRotate,cross3,Matrix.one_apply]
    spin_components
  rw [d 0,d 1,d 2] at D
  have S : q.1^2+dot q.2 q.2=1 := N
  have A : q.1^2=1 := by linarith only [D,S]
  have B : (q.2 0)^2+(q.2 1)^2+(q.2 2)^2=0 := by
    have T : dot q.2 q.2=(q.2 0)^2+(q.2 1)^2+(q.2 2)^2 := by unfold dot; ring
    rw [T] at S
    linarith only [S,A]
  have Z : q.2=0 := by
    have S0 : (q.2 0)^2=0 := by linarith only [B,sq_nonneg (q.2 0),sq_nonneg (q.2 1),sq_nonneg (q.2 2)]
    have S1 : (q.2 1)^2=0 := by linarith only [B,sq_nonneg (q.2 0),sq_nonneg (q.2 1),sq_nonneg (q.2 2)]
    have S2 : (q.2 2)^2=0 := by linarith only [B,sq_nonneg (q.2 0),sq_nonneg (q.2 1),sq_nonneg (q.2 2)]
    funext i
    fin_cases i
    · change q.2 (0:Ix3)=0
      exact mul_self_eq_zero.mp (by simpa only [pow_two] using S0)
    · change q.2 (1:Ix3)=0
      exact mul_self_eq_zero.mp (by simpa only [pow_two] using S1)
    · change q.2 (2:Ix3)=0
      exact mul_self_eq_zero.mp (by simpa only [pow_two] using S2)
  have H : (q.1-1)*(q.1+1)=0 := by nlinarith only [A]
  rcases mul_eq_zero.mp H with h | h
  · left
    apply Prod.ext
    · change q.1=1
      linarith only [h]
    · exact Z
  · right
    apply Prod.ext
    · change q.1= -1
      linarith only [h]
    · change q.2= -(0:Tangent)
      rw [neg_zero]
      exact Z

theorem actual_native_quaternion_two_lifts_relative_sign (q p : NativeSpinQuaternion)
    (Q : nativeSpinQNorm q=1) (P : nativeSpinQNorm p=1)
    (E : nativeSpinQMatrix q=nativeSpinQMatrix p) :
    q=p ∨ q= -p := by
  let s := nativeSpinQProduct q (nativeSpinQConj p)
  have N : nativeSpinQNorm s=1 := by
    change nativeSpinQNorm (nativeSpinQProduct q (nativeSpinQConj p))=1
    rw [actual_spin_quaternion_norm_product,actual_native_quaternion_conj_norm,Q,P,one_mul]
  have R : nativeSpinQMatrix s=1 := by
    change nativeSpinQMatrix (nativeSpinQProduct q (nativeSpinQConj p))=1
    rw [actual_spin_quaternion_real_rotation_composes,E,←actual_spin_quaternion_real_rotation_composes,
      actual_native_quaternion_prod_conj,P]
    exact actual_native_quaternion_matrix_one
  have prod : nativeSpinQProduct s p=q := by
    have A : nativeSpinQAction (nativeSpinQProduct s p) nativeSpinReference=
        nativeSpinQAction q nativeSpinReference := by
      rw [←actual_c30r_spin_quaternion_compose]
      change nativeSpinQAction (nativeSpinQProduct q (nativeSpinQConj p))
        (nativeSpinQAction p nativeSpinReference)=_
      rw [←actual_c30r_spin_quaternion_compose,(actual_c30r_spin_quaternion_inverse_action p P _).2]
    simpa only [actual_native_spin_quaternion_reads_reference] using
      congrArg actualNativeQuaternionOfSpin A
  rcases actual_native_quaternion_kernel_sign s N R with h | h
  · left
    rw [←prod,h]
    apply Prod.ext
    · simp only [actualSpinQOne,nativeSpinQProduct]
      spin_components
    · funext i
      fin_cases i <;> simp only [actualSpinQOne,nativeSpinQProduct,cross3] <;> spin_components
  · right
    rw [←prod,h]
    apply Prod.ext
    · simp only [actualSpinQOne,nativeSpinQProduct]
      spin_components
    · funext i
      fin_cases i <;> simp only [actualSpinQOne,nativeSpinQProduct,cross3] <;> spin_components

def actualNativeQuaternionPair (q p : NativeSpinQuaternion) : ℝ :=
  q.1*p.1+dot q.2 p.2
 
def actualNativeRelativeSpinSign (q p : NativeSpinQuaternion) : ZMod 2 :=
  if 0<actualNativeQuaternionPair q p then 0 else 1

theorem actual_native_relative_spin_sign_reads (q p : NativeSpinQuaternion)
    (Q : nativeSpinQNorm q=1) (P : nativeSpinQNorm p=1)
    (E : nativeSpinQMatrix q=nativeSpinQMatrix p) :
    (actualNativeQuaternionPair q p=1 ∨ actualNativeQuaternionPair q p= -1) ∧
    (if actualNativeRelativeSpinSign q p=0 then p else -p)=q := by
  rcases actual_native_quaternion_two_lifts_relative_sign q p Q P E with rfl | h
  · have D : actualNativeQuaternionPair q q=1 := by
      unfold actualNativeQuaternionPair
      change q.1^2+dot q.2 q.2=1 at Q
      rw [←Q]
      ring
    exact ⟨Or.inl D, by simp [actualNativeRelativeSpinSign,D]⟩
  · have D : actualNativeQuaternionPair q p= -1 := by
      rw [h]
      unfold actualNativeQuaternionPair
      change p.1^2+dot p.2 p.2=1 at P
      rw [←P]
      spin_components
    refine ⟨Or.inr D,?_⟩
    have EE : actualNativeRelativeSpinSign q p ≠ 0 := by simp [actualNativeRelativeSpinSign,D]
    simpa only [ite_eq_right EE] using h.symm

theorem actual_native_relative_spin_sign_locally_constant {E : Type*} [TopologicalSpace E]
    (q p : E→NativeSpinQuaternion) (x : E)
    (C : ContinuousAt (fun y=>actualNativeQuaternionPair (q y) (p y)) x)
    (H : ∀ᶠ y in 𝓝 x,nativeSpinQNorm (q y)=1 ∧ nativeSpinQNorm (p y)=1 ∧
      nativeSpinQMatrix (q y)=nativeSpinQMatrix (p y)) :
    (fun y=>actualNativeRelativeSpinSign (q y) (p y))=ᶠ[𝓝 x]
      (fun _=>actualNativeRelativeSpinSign (q x) (p x)) := by
  let φ := fun y=>actualNativeQuaternionPair (q y) (p y)
  obtain ⟨Q,P,R⟩ := H.self_of_nhds
  rcases (actual_native_relative_spin_sign_reads _ _ Q P R).1 with h | h
  · have h0 : 0<φ x := by change 0<actualNativeQuaternionPair (q x) (p x); rw [h]; exact zero_lt_one
    have N : ∀ᶠ y in 𝓝 x,0<φ y :=
      C.eventually ((isOpen_Ioi : IsOpen (Ioi (0:ℝ))).mem_nhds h0)
    filter_upwards [N] with y hy
    change 0<actualNativeQuaternionPair (q y) (p y) at hy
    change 0<actualNativeQuaternionPair (q x) (p x) at h0
    simp [actualNativeRelativeSpinSign,hy,h0]
  · have h0 : φ x<0 := by change actualNativeQuaternionPair (q x) (p x)<0; rw [h]; norm_num
    have N : ∀ᶠ y in 𝓝 x,φ y<0 :=
      C.eventually ((isOpen_Iio : IsOpen (Iio (0:ℝ))).mem_nhds h0)
    filter_upwards [N] with y hy
    change actualNativeQuaternionPair (q y) (p y)<0 at hy
    change actualNativeQuaternionPair (q x) (p x)<0 at h0
    simp [actualNativeRelativeSpinSign,not_lt.mpr hy.le,not_lt.mpr h0.le]

#print axioms actual_native_quaternion_kernel_sign
#print axioms actual_native_quaternion_two_lifts_relative_sign
#print axioms actual_native_relative_spin_sign_reads
#print axioms actual_native_relative_spin_sign_locally_constant
end
end EMClassification.Tod3.SpinClifford
