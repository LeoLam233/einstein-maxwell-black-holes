import integration_tod3.SpinActualNativeQuaternionJets
import integration_tod3.SpinActualNativeOrthoSpinCurvature

/-! A unit parallel spinor explicitly produces a positive closed
orthonormal coframe of the same physical flat conformal metric.
C30R can integrate this coframe instead of constructing an
additional parallel-transport flow. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeRotationConnectionMatrix (a : Tangent) : SpinRealMatrix :=
  !![0,-a 0,-a 1;a 0,0,-a 2;a 1,a 2,0]

theorem actual_native_rotation_connection_matrix_reads_skew (A : SpinRealMatrix)
    (h : A.transpose+A=0) :
    actualNativeRotationConnectionMatrix (actualSpinSkewCoefficients A)=A := by
  have eq (a b : Ix3) : A a b= -A b a := by
    have W := congrArg (fun M : SpinRealMatrix=>M b a) h
    change A a b+A b a=0 at W
    linarith only [W]
  have d (a : Ix3) : A a a=0 := by linarith only [eq a a]
  ext a b
  fin_cases a <;> fin_cases b
  · exact (d 0).symm
  · exact (eq 0 1).symm
  · exact (eq 0 2).symm
  · rfl
  · exact (d 1).symm
  · exact (eq 1 2).symm
  · rfl
  · rfl
  · exact (d 2).symm

set_option maxHeartbeats 1600000 in
theorem actual_native_spin_rotation_parallel_logarithmic_jet
    (q : NativeSpinQuaternion) (a : Tangent) :
    actualNativeSpinQMatrixDelta q (-nativeSpinQProduct (actualNativeSpinConnectionQuaternion a) q)=
      -(actualNativeRotationConnectionMatrix a*nativeSpinQMatrix q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualNativeSpinQMatrixDelta,actualNativeSpinConnectionQuaternion,
      actualNativeRotationConnectionMatrix,nativeSpinQProduct,nativeSpinQMatrix,nativeSpinQRotate,cross3,
      Matrix.vecMul,dotProduct,Matrix.one_apply,Fin.sum_univ_succ] <;> spin_components

def actualNativeParallelSpinCoframe (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel) :
    SpinRealMatrix := (nativeSpinQMatrix (actualNativeQuaternionOfSpin (z x))).transpose*
      actualSpinCoframe (h x)

theorem actual_native_parallel_spin_coframe_metric_and_orientation
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel)
    (S : ∀ a b,h x a b=h x b a) (P : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (unit : sqSpin (z x)=1) :
    let C := actualNativeParallelSpinCoframe h z x
    C.transpose*C=h x ∧ 0<C.det := by
  dsimp only
  let q := actualNativeQuaternionOfSpin (z x)
  let R := nativeSpinQMatrix q
  let C := actualSpinCoframe (h x)
  have U : nativeSpinQNorm q=1 := (actual_native_quaternion_norm_same_spin (z x)).trans unit
  have B : R.transpose*R=1 := by
    rw [show R.transpose*R=(nativeSpinQNorm q)^2 • (1:SpinRealMatrix)
      from actual_c30r_spin_quaternion_matrix_real_frame q,U,one_pow,one_smul]
  have D : R.det=1 := by
    rw [show R.det=(nativeSpinQNorm q)^3 from actual_c30r_spin_quaternion_matrix_det q,U,one_pow]
  have DU : IsUnit R.det := D.symm ▸ isUnit_one
  have M : R.transpose=R⁻¹ := by
    calc
      _=R.transpose*(R*R⁻¹) := by rw [Matrix.mul_nonsing_inv _ DU,Matrix.mul_one]
      _=(R.transpose*R)*R⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _=_ := by rw [B,Matrix.one_mul]
  have N : R*R.transpose=1 := by rw [M,Matrix.mul_nonsing_inv _ DU]
  have G := actual_spin_coframe_gram_positive (h x) S P
  constructor
  · change (R.transpose*C).transpose*(R.transpose*C)=h x
    calc
      _=C.transpose*(R*R.transpose)*C := by
        simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
      _=_ := by rw [N,Matrix.mul_one]; exact G.1
  · change 0<(R.transpose*C).det
    rw [Matrix.det_mul,Matrix.det_transpose,D,one_mul]
    exact G.2

theorem actual_native_parallel_spin_coframe_covariant_constant
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (S : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (i : Ix3) (parallel : actualNativeSpinCov h i z x=0) :
    actualNativeSpinPartialMatrix (actualNativeParallelSpinCoframe h z) i x=
      actualNativeParallelSpinCoframe h z x*actualNativeSpinGamma h i x := by
  let q := fun y=>actualNativeQuaternionOfSpin (z y)
  let R := fun y=>nativeSpinQMatrix (q y)
  let C := fun y=>actualSpinCoframe (h y)
  let F := actualSpinFrame (h x)
  let Γ := actualNativeSpinGamma h i x
  let A := actualNativeSpinConnection h i x
  let a := actualNativeSpinFrameGamma h x i
  have q0 : DifferentiableAt ℝ (fun y=>(q y).1) x :=
    (Complex.reCLM.hasFDerivAt.comp x (zd 0).hasFDerivAt).differentiableAt
  have qv (k : Ix3) : DifferentiableAt ℝ (fun y=>(q y).2 k) x := by
    fin_cases k
    · exact (Complex.imCLM.hasFDerivAt.comp x (zd 1).hasFDerivAt).differentiableAt
    · exact (Complex.reCLM.hasFDerivAt.comp x (zd 1).hasFDerivAt).differentiableAt.neg
    · exact (Complex.imCLM.hasFDerivAt.comp x (zd 0).hasFDerivAt).differentiableAt
  have Dr (j k : Ix3) : DifferentiableAt ℝ (fun y=>R y j k) x := by
    have E : (fun y=>R y j k)=(fun y=>((q y).1^2-dot (q y).2 (q y).2)*(1:SpinRealMatrix) j k+
      2*(q y).2 j*(q y).2 k-2*(q y).1*cross3 (q y).2 (fun a=>(1:SpinRealMatrix) a k) j) :=
      funext (fun y=>actual_native_SpinQMatrix_slot_law (q y) j k)
    have Q : DifferentiableAt ℝ (fun y=>dot (q y).2 (q y).2) x :=
      (((qv 0).mul (qv 0)).add ((qv 1).mul (qv 1))).add ((qv 2).mul (qv 2))
    let t := fun a=>(1:SpinRealMatrix) a k
    have T : DifferentiableAt ℝ (fun y=>cross3 (q y).2 t j) x := by
      fin_cases j
      · exact ((qv 1).mul (differentiableAt_const (t 2))).sub ((qv 2).mul (differentiableAt_const (t 1)))
      · exact ((qv 2).mul (differentiableAt_const (t 0))).sub ((qv 0).mul (differentiableAt_const (t 2)))
      · exact ((qv 0).mul (differentiableAt_const (t 1))).sub ((qv 1).mul (differentiableAt_const (t 0)))
    rw [E]
    exact ((((q0.pow 2).sub Q).mul (differentiableAt_const _)).add
      (((differentiableAt_const (2:ℝ)).mul (qv j)).mul (qv k))).sub
      (((differentiableAt_const (2:ℝ)).mul q0).mul T)
  have Rc : actualNativeSpinPartialMatrix R i x= -(A*R x) := by
    have L : actualNativeSpinPartialMatrix R i x=actualNativeSpinQMatrixDelta (q x)
        (-nativeSpinQProduct (actualNativeSpinConnectionQuaternion a) (q x)) := by
      rw [←actual_native_quaternion_parallel_spin_jet h z x i zd parallel]
      ext j k
      exact actual_native_spinQMatrix_physical_axis_partial q x i j k q0 qv
    have sk : A.transpose+A=0 := (actual_native_same_h_produces_spin_connection Ω O h x hx H S P i).1
    rw [L,actual_native_spin_rotation_parallel_logarithmic_jet]
    change -(actualNativeRotationConnectionMatrix (actualSpinSkewCoefficients A)*R x)=-(A*R x)
    rw [actual_native_rotation_connection_matrix_reads_skew A sk]
  have sk : A.transpose+A=0 := (actual_native_same_h_produces_spin_connection Ω O h x hx H S P i).1
  have sk' : A.transpose= -A := eq_neg_of_add_eq_zero_left sk
  have Rt : actualNativeSpinPartialMatrix (fun y=>(R y).transpose) i x=(R x).transpose*A := by
    rw [actual_native_spin_PartialMatrix_transpose,Rc,Matrix.transpose_neg,Matrix.transpose_mul,
      sk',Matrix.mul_neg,neg_neg]
  obtain ⟨Cd,_⟩ := actual_native_spin_frames_smooth Ω h H S P
  have d (a b : Ix3) : DifferentiableAt ℝ (fun y=>C y a b) x :=
    ((Cd a b).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have v : F*C x=1 := (actual_spin_coframe_dual_exact (h x) (S x hx) (P x hx)).2
  have M : A*C x=C x*Γ-actualNativeSpinPartialMatrix C i x := by
    change ((C x*Γ-actualNativeSpinPartialMatrix C i x)*F)*C x=_
    rw [Matrix.mul_assoc,v,Matrix.mul_one]
  change actualNativeSpinPartialMatrix (fun y=>(R y).transpose*C y) i x=((R x).transpose*C x)*Γ
  calc
    _=actualNativeSpinPartialMatrix (fun y=>(R y).transpose) i x*C x+
      (R x).transpose*actualNativeSpinPartialMatrix C i x :=
      actual_native_spin_PartialMatrix_mul _ _ i x (fun j k=>Dr k j) d
    _=(R x).transpose*(A*C x+actualNativeSpinPartialMatrix C i x) := by
      rw [Rt,Matrix.mul_add,Matrix.mul_assoc]
    _=_ := by rw [M,sub_add_cancel,Matrix.mul_assoc]

#print axioms actual_native_spin_rotation_parallel_logarithmic_jet
#print axioms actual_native_parallel_spin_coframe_metric_and_orientation
#print axioms actual_native_parallel_spin_coframe_covariant_constant
end
end EMClassification.Tod3.SpinClifford

