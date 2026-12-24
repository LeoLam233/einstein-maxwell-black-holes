import integration_tod3.SpinActualNativeQuaternionFromSpinor
import integration_tod3.SpinActualNativeSpinCurrent

/-! True spatial jets of the quaternion read from the actual
two-component spinor; the same chart spin connection gives the
left logarithmic derivative of the actual real rotation. -/
namespace EMClassification.Tod3.SpinClifford
open PairedGeometry
open scoped BigOperators
noncomputable section

def actualNativeQuaternionPartial (q : SpaceModel→NativeSpinQuaternion)
    (x : SpaceModel) (i : Ix3) : NativeSpinQuaternion :=
  (normCutSpatialPartial (fun y=>(q y).1) x i,
    fun a=>normCutSpatialPartial (fun y=>(q y).2 a) x i)

def actualNativeSpinQMatrixDelta (q D : NativeSpinQuaternion) : SpinRealMatrix :=
  fun a b=>2*(q.1*D.1-dot q.2 D.2)*(1:SpinRealMatrix) a b+
    2*(D.2 a*q.2 b+q.2 a*D.2 b)-2*D.1*(cross3 q.2 (fun k=>(1:SpinRealMatrix) k b)) a-
      2*q.1*(cross3 D.2 (fun k=>(1:SpinRealMatrix) k b)) a

theorem actual_native_SpinQMatrix_slot_law (q : NativeSpinQuaternion) (a b : Ix3) :
    nativeSpinQMatrix q a b=
      (q.1^2-dot q.2 q.2)*(1:SpinRealMatrix) a b+2*q.2 a*q.2 b-
        2*q.1*cross3 q.2 (fun k=>(1:SpinRealMatrix) k b) a := by
  have E : dot q.2 (fun k=>(1:SpinRealMatrix) k b)=q.2 b := by
    fin_cases b <;> simp [dot,Matrix.one_apply]
  change (q.1^2-dot q.2 q.2)*(1:SpinRealMatrix) a b+
    (2*dot q.2 (fun k=>(1:SpinRealMatrix) k b))*q.2 a-
      (2*q.1)*cross3 q.2 (fun k=>(1:SpinRealMatrix) k b) a=_
  rw [E]
  ring

theorem actual_native_QuaternionOfSpin_physical_partial
    (z : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    actualNativeQuaternionPartial (fun y=>actualNativeQuaternionOfSpin (z y)) x i=
      actualNativeQuaternionOfSpin (actualNativeSpinPartial i z x) := by
  have R (a : Fin 2) := (Complex.reCLM.hasFDerivAt.comp x (zd a).hasFDerivAt).fderiv
  have I (a : Fin 2) := (Complex.imCLM.hasFDerivAt.comp x (zd a).hasFDerivAt).fderiv
  have E (a : Fin 2) : normCutSpatialPartial (fun y=>(z y a).re) x i=(actualNativeSpinPartial i z x a).re := by
    unfold normCutSpatialPartial actualNativeSpinPartial
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) (R a)
  have K (a : Fin 2) : normCutSpatialPartial (fun y=>(z y a).im) x i=(actualNativeSpinPartial i z x a).im := by
    unfold normCutSpatialPartial actualNativeSpinPartial
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) (I a)
  apply Prod.ext
  · exact E 0
  · funext a
    fin_cases a
    · exact K 1
    · change normCutSpatialPartial (fun y=> -(z y 1).re) x i= -(actualNativeSpinPartial i z x 1).re
      have M := ((Complex.reCLM.hasFDerivAt.comp x (zd 1).hasFDerivAt).neg).fderiv
      exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) M
    · exact K 0

theorem actual_native_QuaternionOfSpin_neg (z : Spin) :
    actualNativeQuaternionOfSpin (-z)= -actualNativeQuaternionOfSpin z := by
  apply Prod.ext
  · simp [actualNativeQuaternionOfSpin]
  · funext a
    fin_cases a <;> simp [actualNativeQuaternionOfSpin]

theorem actual_native_quaternion_parallel_spin_jet (h : SpatialCov2)
    (z : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (parallel : actualNativeSpinCov h i z x=0) :
    actualNativeQuaternionPartial (fun y=>actualNativeQuaternionOfSpin (z y)) x i=
      -nativeSpinQProduct (actualNativeSpinConnectionQuaternion (actualNativeSpinFrameGamma h x i))
        (actualNativeQuaternionOfSpin (z x)) := by
  have P : actualNativeSpinPartial i z x=
      -writtenSpinConnection (actualNativeSpinFrameGamma h x i) (z x) :=
    eq_neg_of_add_eq_zero_left parallel
  rw [actual_native_QuaternionOfSpin_physical_partial z x i zd,P,actual_native_QuaternionOfSpin_neg,
    actual_native_spin_quaternion_connection_reads]

theorem actual_native_spinQMatrix_physical_axis_partial
    (q : SpaceModel→NativeSpinQuaternion) (x : SpaceModel) (i a b : Ix3)
    (q0 : DifferentiableAt ℝ (fun y=>(q y).1) x)
    (qv : ∀ k,DifferentiableAt ℝ (fun y=>(q y).2 k) x) :
    actualNativeSpinPartialMatrix (fun y=>nativeSpinQMatrix (q y)) i x a b=
      actualNativeSpinQMatrixDelta (q x) (actualNativeQuaternionPartial q x i) a b := by
  let Q := q x
  let D := actualNativeQuaternionPartial q x i
  let e := fun k=>(1:SpinRealMatrix) k b
  let l (s : ℝ) := x+s • endUnitAxis i
  let c (y : SpaceModel) := cross3 (q y).2 e a
  have A : HasDerivAt (fun s=> (q (l s)).1) D.1 0 :=
    actual_native_scalar_hasAxisDeriv _ x i q0
  have V (k : Ix3) : HasDerivAt (fun s=> (q (l s)).2 k) (D.2 k) 0 :=
    actual_native_scalar_hasAxisDeriv _ x i (qv k)
  have C : HasDerivAt (fun s=>c (l s)) (cross3 D.2 e a) 0 := by
    fin_cases a
    · exact ((V 1).mul_const (e 2)).sub ((V 2).mul_const (e 1))
    · exact ((V 2).mul_const (e 0)).sub ((V 0).mul_const (e 2))
    · exact ((V 0).mul_const (e 1)).sub ((V 1).mul_const (e 0))
  have cd : DifferentiableAt ℝ c x := by
    fin_cases a
    · exact ((qv 1).mul (differentiableAt_const (e 2))).sub ((qv 2).mul (differentiableAt_const (e 1)))
    · exact ((qv 2).mul (differentiableAt_const (e 0))).sub ((qv 0).mul (differentiableAt_const (e 2)))
    · exact ((qv 0).mul (differentiableAt_const (e 1))).sub ((qv 1).mul (differentiableAt_const (e 0)))
  have N : HasDerivAt (fun s=>dot (q (l s)).2 (q (l s)).2) (2*dot Q.2 D.2) 0 := by
    have T := ((((V 0).mul (V 0)).add ((V 1).mul (V 1))).add ((V 2).mul (V 2)))
    convert T using 1
    · funext s
      rfl
    · have l0 : l 0=x := by simp [l]
      rw [l0]
      change 2*dot (q x).2 D.2=_
      unfold dot
      ring
  have nd : DifferentiableAt ℝ (fun y=>dot (q y).2 (q y).2) x :=
    ((((qv 0).mul (qv 0)).add ((qv 1).mul (qv 1))).add ((qv 2).mul (qv 2)))
  let f : SpaceModel→ℝ := fun y=>(((q y).1)^2-dot (q y).2 (q y).2)*e a+
    2*((q y).2 a*(q y).2 b)-2*((q y).1*c y)
  have fD : DifferentiableAt ℝ f x :=
    ((((q0.pow 2).sub nd).mul (differentiableAt_const (e a))).add
      ((differentiableAt_const (2:ℝ)).mul ((qv a).mul (qv b)))).sub
      ((differentiableAt_const (2:ℝ)).mul (q0.mul cd))
  have E : (fun y=>nativeSpinQMatrix (q y) a b)=f := by
    funext y
    rw [actual_native_SpinQMatrix_slot_law]
    change _=((q y).1^2-dot (q y).2 (q y).2)*e a+
      2*((q y).2 a*(q y).2 b)-2*((q y).1*c y)
    unfold c
    ring
  have L := (((A.pow 2).sub N).mul_const (e a)).add (((V a).mul (V b)).const_mul 2)
  have J := L.sub ((A.mul C).const_mul 2)
  have P : HasDerivAt (fun s=>f (l s)) (actualNativeSpinQMatrixDelta Q D a b) 0 := by
    convert J using 1
    simp only [l,zero_smul,add_zero,actualNativeSpinQMatrixDelta,Q,c,e]
    ring
  change normCutSpatialPartial (fun y=>nativeSpinQMatrix (q y) a b) x i=_
  rw [E]
  exact (actual_native_scalar_hasAxisDeriv f x i fD).unique P

#print axioms actual_native_QuaternionOfSpin_physical_partial
#print axioms actual_native_quaternion_parallel_spin_jet
#print axioms actual_native_spinQMatrix_physical_axis_partial
end
end EMClassification.Tod3.SpinClifford

