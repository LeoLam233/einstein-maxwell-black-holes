import integration_tod3.SpinActualQuaternionGaugeDerivative
import integration_tod3.SpinActualNativeRegularizerDerivatives

/-! True first derivative of the lifted overlap acting on the
same two spinor components. Unit sphere tangency is read from the
actual unit lift germ rather than supplied as an independent jet. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

theorem actual_native_spin_quaternion_matrix_diff
    (q : SpaceModel→NativeSpinQuaternion) (x : SpaceModel)
    (q0 : DifferentiableAt ℝ (fun y=>(q y).1) x)
    (qv : ∀ a,DifferentiableAt ℝ (fun y=>(q y).2 a) x) (a b : Ix3) :
    DifferentiableAt ℝ (fun y=>nativeSpinQMatrix (q y) a b) x := by
  have E : (fun y=>nativeSpinQMatrix (q y) a b)=(fun y=>((q y).1^2-dot (q y).2 (q y).2)*(1:SpinRealMatrix) a b+
    2*(q y).2 a*(q y).2 b-2*(q y).1*cross3 (q y).2 (fun c=>(1:SpinRealMatrix) c b) a) :=
    funext (fun y=>actual_native_SpinQMatrix_slot_law (q y) a b)
  have Q : DifferentiableAt ℝ (fun y=>dot (q y).2 (q y).2) x :=
    (((qv 0).mul (qv 0)).add ((qv 1).mul (qv 1))).add ((qv 2).mul (qv 2))
  let t := fun c=>(1:SpinRealMatrix) c b
  have T : DifferentiableAt ℝ (fun y=>cross3 (q y).2 t a) x := by
    fin_cases a
    · exact ((qv 1).mul (differentiableAt_const (t 2))).sub ((qv 2).mul (differentiableAt_const (t 1)))
    · exact ((qv 2).mul (differentiableAt_const (t 0))).sub ((qv 0).mul (differentiableAt_const (t 2)))
    · exact ((qv 0).mul (differentiableAt_const (t 1))).sub ((qv 1).mul (differentiableAt_const (t 0)))
  rw [E]
  exact ((((q0.pow 2).sub Q).mul (differentiableAt_const _)).add
    (((differentiableAt_const (2:ℝ)).mul (qv a)).mul (qv b))).sub
    (((differentiableAt_const (2:ℝ)).mul q0).mul T)

theorem actual_native_spin_quaternion_unit_germ_derivative_tangent
    (q : SpaceModel→NativeSpinQuaternion) (x : SpaceModel) (i : Ix3)
    (q0 : DifferentiableAt ℝ (fun y=>(q y).1) x)
    (qv : ∀ a,DifferentiableAt ℝ (fun y=>(q y).2 a) x)
    (U : ∀ᶠ y in 𝓝 x,nativeSpinQNorm (q y)=1) :
    actualNativeQuaternionTangent (q x) (actualNativeQuaternionPartial q x i) := by
  let l (s : ℝ) := x+s • endUnitAxis i
  let Q := q x
  let D := actualNativeQuaternionPartial q x i
  have u0 : HasDerivAt (fun s=>(q (l s)).1) D.1 0 := actual_native_scalar_hasAxisDeriv _ x i q0
  have uv (a : Ix3) : HasDerivAt (fun s=>(q (l s)).2 a) (D.2 a) 0 :=
    actual_native_scalar_hasAxisDeriv _ x i (qv a)
  have h : HasDerivAt (fun s=>nativeSpinQNorm (q (l s))) (2*(Q.1*D.1+dot Q.2 D.2)) 0 := by
    have G := (((u0.pow 2).add ((uv 0).mul (uv 0))).add ((uv 1).mul (uv 1))).add ((uv 2).mul (uv 2))
    convert G using 1
    · funext s
      change (q (l s)).1^2+dot (q (l s)).2 (q (l s)).2=
        (q (l s)).1^2+(q (l s)).2 0*(q (l s)).2 0+
          (q (l s)).2 1*(q (l s)).2 1+(q (l s)).2 2*(q (l s)).2 2
      unfold dot
      ring
    · simp only [l,zero_smul,add_zero,Q,dot]
      ring
  have lc : ContinuousAt l 0 := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have E : (fun s=>nativeSpinQNorm (q (l s)))=ᶠ[𝓝 (0:ℝ)] (fun _=>1) := by
    have N : Filter.Tendsto l (𝓝 0) (𝓝 x) := by simpa [l] using lc.tendsto
    exact N.eventually U
  have T := (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq E
  have K := h.unique T
  change Q.1*D.1+dot Q.2 D.2=0
  linarith only [K]

theorem actual_native_spin_quaternion_action_axis_leibniz
    (q : SpaceModel→NativeSpinQuaternion) (z : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (q0 : DifferentiableAt ℝ (fun y=>(q y).1) x)
    (qv : ∀ a,DifferentiableAt ℝ (fun y=>(q y).2 a) x)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    actualNativeSpinPartial i (fun y=>nativeSpinQAction (q y) (z y)) x=
      nativeSpinQAction (actualNativeQuaternionPartial q x i) (z x)+
        nativeSpinQAction (q x) (actualNativeSpinPartial i z x) := by
  let dV := actualNativeQuaternionPartial q x i
  let D := actualNativeSpinPartial i z x
  obtain ⟨vc,vr⟩ := actual_native_spin_clifford_deriv (fun y=>(q y).2) z x i qv zd
  have jet (a : Fin 2) :
      actualNativeSpinPartial i (fun y=>nativeSpinQAction (q y) (z y)) x a=
        (dV.1:ℂ)*z x a+((q x).1:ℂ)*D a+
          actualNativeSpinPartial i (fun y=>clV (q y).2 (z y)) x a := by
    let g := fun y:SpaceModel=>((q y).1:ℂ)
    have gd := Complex.ofRealCLM.hasFDerivAt.comp x q0.hasFDerivAt
    change HasFDerivAt g (Complex.ofRealCLM.comp (fderiv ℝ (fun y=>(q y).1) x)) x at gd
    have K := (gd.mul (zd a).hasFDerivAt).add (vc a).hasFDerivAt
    change HasFDerivAt (fun y=>nativeSpinQAction (q y) (z y) a) _ x at K
    unfold actualNativeSpinPartial
    rw [K.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]
    change ((q x).1:ℂ)*D a+z x a*(dV.1:ℂ)+_=_
    ring
  funext a
  rw [jet a,vr]
  change _=nativeSpinQAction dV (z x) a+nativeSpinQAction (q x) D a
  unfold nativeSpinQAction
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change (dV.1:ℂ)*z x a+((q x).1:ℂ)*D a+
    (clV dV.2 (z x) a+clV (q x).2 D a)=_
  ring

theorem actual_native_spin_quaternion_action_sub_left (q s : NativeSpinQuaternion) (z : Spin) :
    nativeSpinQAction (q-s) z=nativeSpinQAction q z-nativeSpinQAction s z := by
  funext a
  fin_cases a <;> apply Complex.ext <;>
    simp only [nativeSpinQAction,Prod.fst_sub,Prod.snd_sub] <;> spin_components

theorem actual_native_spin_axis_covariant_lift_same_connection
    (q : SpaceModel→NativeSpinQuaternion) (z : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (q0 : DifferentiableAt ℝ (fun y=>(q y).1) x)
    (qv : ∀ a,DifferentiableAt ℝ (fun y=>(q y).2 a) x)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (U : ∀ᶠ y in 𝓝 x,nativeSpinQNorm (q y)=1) (b c : Tangent)
    (rot : actualNativeSpinPartialMatrix (fun y=>nativeSpinQMatrix (q y)) i x=
      nativeSpinQMatrix (q x)*actualNativeRotationConnectionMatrix b-
        actualNativeRotationConnectionMatrix c*nativeSpinQMatrix (q x)) :
    actualNativeSpinPartial i (fun y=>nativeSpinQAction (q y) (z y)) x+
      writtenSpinConnection c (nativeSpinQAction (q x) (z x))=
    nativeSpinQAction (q x) (actualNativeSpinPartial i z x+writtenSpinConnection b (z x)) := by
  have R : actualNativeSpinPartialMatrix (fun y=>nativeSpinQMatrix (q y)) i x=
      actualNativeSpinQMatrixDelta (q x) (actualNativeQuaternionPartial q x i) := by
    ext a j
    exact actual_native_spinQMatrix_physical_axis_partial q x i a j q0 qv
  have D := actual_native_spin_lift_derivative_from_real_connection (q x) _
    U.self_of_nhds (actual_native_spin_quaternion_unit_germ_derivative_tangent q x i q0 qv U) b c (R.symm.trans rot)
  rw [actual_native_spin_quaternion_action_axis_leibniz q z x i q0 qv zd,D,
    actual_native_spin_quaternion_action_sub_left,
    ←actual_c30r_spin_quaternion_compose,←actual_c30r_spin_quaternion_compose,
    actual_native_spin_connection_quaternion_action,actual_native_spin_connection_quaternion_action]
  have e : nativeSpinQAction (q x) (actualNativeSpinPartial i z x+writtenSpinConnection b (z x))=
      nativeSpinQAction (q x) (actualNativeSpinPartial i z x)+
        nativeSpinQAction (q x) (writtenSpinConnection b (z x)) := by
    funext a
    fin_cases a <;> apply Complex.ext <;> simp only [nativeSpinQAction] <;> spin_components
  rw [e]
  abel

#print axioms actual_native_spin_quaternion_matrix_diff
#print axioms actual_native_spin_quaternion_unit_germ_derivative_tangent
#print axioms actual_native_spin_quaternion_action_axis_leibniz
#print axioms actual_native_spin_axis_covariant_lift_same_connection
end
end EMClassification.Tod3.SpinClifford