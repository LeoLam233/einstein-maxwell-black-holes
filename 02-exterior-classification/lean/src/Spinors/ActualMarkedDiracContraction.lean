import integration_tod3.SpinActualMarkedAtlasConnection
import integration_tod3.SpinActualNativeCovariantClifford

/-! The true pointwise Clifford trace of a covariant spinor
gradient. Contracting the real inverse coframe transports two
written chart expressions to the same physical Dirac value. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

def actualMarkedFrameRow (P : SpinRealMatrix) (i : Ix3) : Tangent := fun a=>P⁻¹ i a

theorem actual_native_quaternion_rotation_mulVec (q : NativeSpinQuaternion) (v : Tangent) :
    nativeSpinQRotate q v=(nativeSpinQMatrix q).mulVec v := by
  funext i
  fin_cases i <;>
    simp [nativeSpinQRotate,nativeSpinQMatrix,Matrix.mulVec,dotProduct,cross3,
      Matrix.one_apply,Fin.sum_univ_succ] <;> spin_components

theorem actual_spin_unit_quaternion_intertwines
    (q : NativeSpinQuaternion) (U : nativeSpinQNorm q=1) (v : Tangent) (z : Spin) :
    nativeSpinQAction q (clV v z)=clV (nativeSpinQRotate q v) (nativeSpinQAction q z) := by
  have R := actual_c30r_spin_quaternion_rotation_intertwines q v (nativeSpinQAction q z)
  rw [(actual_c30r_spin_quaternion_inverse_action q U z).2] at R
  exact R

def actualNativeQuaternionActionLinear (q : NativeSpinQuaternion) : Spin→ₗ[ℝ]Spin where
  toFun := nativeSpinQAction q
  map_add' z w := by
    funext a
    fin_cases a <;> apply Complex.ext <;> simp only [nativeSpinQAction] <;> spin_components
  map_smul' c z := by
    funext a
    fin_cases a <;> apply Complex.ext <;>
      simp only [nativeSpinQAction,Pi.smul_apply,Complex.real_smul,RingHom.id_apply] <;> spin_components

theorem actual_native_marked_inverse_frame_rows
    (P Q J : SpinRealMatrix) (q : NativeSpinQuaternion)
    (P₀ : IsUnit P.det) (Q₀ : IsUnit Q.det) (U : nativeSpinQNorm q=1)
    (frame : Q*J=nativeSpinQMatrix q*P) (a : Ix3) :
    (∑ i, J a i • nativeSpinQRotate q (actualMarkedFrameRow P i))=actualMarkedFrameRow Q a := by
  let R := nativeSpinQMatrix q
  have L : R.transpose*R=1 := by
    rw [show R.transpose*R=(nativeSpinQNorm q)^2 • (1:SpinRealMatrix)
      from actual_c30r_spin_quaternion_matrix_real_frame q,U,one_pow,one_smul]
  have u : IsUnit R.det := by
    rw [show R.det=(nativeSpinQNorm q)^3 from actual_c30r_spin_quaternion_matrix_det q,U,one_pow]
    exact isUnit_one
  have r : R*R.transpose=1 := by
    have E := congrArg (fun X : SpinRealMatrix=>X*R⁻¹) L
    have T : R.transpose=R⁻¹ := by
      simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ u,Matrix.mul_one,Matrix.one_mul] using E
    rw [T,Matrix.mul_nonsing_inv _ u]
  have eq : J*(P⁻¹*R.transpose)=Q⁻¹ := by
    calc
      _=(Q⁻¹*Q)*J*(P⁻¹*R.transpose) := by rw [Matrix.nonsing_inv_mul _ Q₀,Matrix.one_mul]
      _=Q⁻¹*(Q*J)*(P⁻¹*R.transpose) := by noncomm_ring
      _=Q⁻¹*(R*(P*P⁻¹)*R.transpose) := by rw [frame]; noncomm_ring
      _=_ := by rw [Matrix.mul_nonsing_inv _ P₀,Matrix.mul_one,r,Matrix.mul_one]
  funext k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actual_native_quaternion_rotation_mulVec,
    actualMarkedFrameRow,Matrix.mulVec,dotProduct]
  have E := congrArg (fun X : SpinRealMatrix=>X a k) eq
  change (J*(P⁻¹*R.transpose)) a k=Q⁻¹ a k at E
  rw [←E,Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  congr 1
  change (∑ b,R k b*(P⁻¹) i b)=(∑ b,(P⁻¹) i b*R k b)
  exact Finset.sum_congr rfl (fun b _=>mul_comm _ _)

theorem actual_native_marked_dirac_clifford_contraction
    (P Q J : SpinRealMatrix) (q : NativeSpinQuaternion)
    (P₀ : IsUnit P.det) (Q₀ : IsUnit Q.det) (U : nativeSpinQNorm q=1)
    (frame : Q*J=nativeSpinQMatrix q*P) (A B : Ix3→Spin)
    (grad : ∀ i,(∑ a,J a i • B a)=nativeSpinQAction q (A i)) :
    nativeSpinQAction q (∑ i,clV (actualMarkedFrameRow P i) (A i))=
      ∑ a,clV (actualMarkedFrameRow Q a) (B a) := by
  let V := fun i=>nativeSpinQRotate q (actualMarkedFrameRow P i)
  calc
    _=∑ i,nativeSpinQAction q (clV (actualMarkedFrameRow P i) (A i)) :=
      map_sum (actualNativeQuaternionActionLinear q) _ _
    _=∑ i,clV (V i) (∑ a,J a i • B a) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [actual_spin_unit_quaternion_intertwines q U,grad i]
    _=∑ i,∑ a,J a i • clV (V i) (B a) := by
      apply Finset.sum_congr rfl
      intro i _
      have H := map_sum (actualNativeCliffordOnSpin (V i)) (fun a=>J a i • B a) Finset.univ
      simp only [map_smul] at H
      exact H
    _=∑ a,∑ i,J a i • clV (V i) (B a) := Finset.sum_comm
    _=∑ a,clV (∑ i,J a i • V i) (B a) := by
      apply Finset.sum_congr rfl
      intro a _
      have H := map_sum (actualNativeCliffordOnVector (B a)) (fun i=>J a i • V i) Finset.univ
      simp only [map_smul] at H
      exact H.symm
    _=_ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [actual_native_marked_inverse_frame_rows P Q J q P₀ Q₀ U frame a]

#print axioms actual_native_quaternion_rotation_mulVec
#print axioms actual_native_marked_inverse_frame_rows
#print axioms actual_native_marked_dirac_clifford_contraction
end
end EMClassification.Tod3.SpinClifford