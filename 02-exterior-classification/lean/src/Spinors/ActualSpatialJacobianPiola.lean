import integration_tod3.SpinActualSpatialVolumeOverlap
import integration_tod3.SpinActualNativeSpinCurrent

/-! C30R spatial chart compatibility of the volume current. The
true Piola cancellation is proved from the actual transition
Hessian and the actual three-dimensional cofactor determinant. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualSpatialJacobian (F : SpaceModel→SpaceModel) (x : SpaceModel) : SpinRealMatrix :=
  actualSpatialTransferMatrix (fderiv ℝ F x)

def actualSpatialNext (i : Ix3) : Ix3 := ![1,2,0] i
def actualSpatialPrev (i : Ix3) : Ix3 := ![2,0,1] i

theorem actual_spatial_positive_adjugate_cyclic
    (A : SpinRealMatrix) (i j : Ix3) :
    A.adjugate i j=
      A (actualSpatialNext j) (actualSpatialNext i)*A (actualSpatialPrev j) (actualSpatialPrev i)-
      A (actualSpatialNext j) (actualSpatialPrev i)*A (actualSpatialPrev j) (actualSpatialNext i) := by
  rw [Matrix.adjugate_apply,Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.updateRow_apply,Pi.single_apply,actualSpatialNext,actualSpatialPrev] <;> ring

theorem actual_spatial_jacobian_slot_jet
    (F : SpaceModel→SpaceModel) (x : SpaceModel) (hf : ContDiffAt ℝ 2 F x) (a b : Ix3) :
    let T := (PiLp.proj 2 (fun _ : Ix3=>ℝ) a).comp
      (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis b))
    HasFDerivAt (fun y=>actualSpatialJacobian F y a b)
      (T.comp (fderiv ℝ (fderiv ℝ F) x)) x := by
  let T := (PiLp.proj 2 (fun _ : Ix3=>ℝ) a).comp
    (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis b))
  have hd := (hf.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have W := T.hasFDerivAt.comp x hd.hasFDerivAt
  change HasFDerivAt (fun y=>T (fderiv ℝ F y)) _ x at W
  have R : (fun y=>actualSpatialJacobian F y a b)=(fun y=>T (fderiv ℝ F y)) := by
    funext y
    exact actual_spatial_transfer_axis _ a b
  rw [R]
  exact W

theorem actual_spatial_jacobian_mixed_jet
    (F : SpaceModel→SpaceModel) (x : SpaceModel) (hf : ContDiffAt ℝ 2 F x) (i k a : Ix3) :
    normCutSpatialPartial (fun y=>actualSpatialJacobian F y a k) x i=
      normCutSpatialPartial (fun y=>actualSpatialJacobian F y a i) x k := by
  unfold normCutSpatialPartial
  rw [(actual_spatial_jacobian_slot_jet F x hf a k).fderiv,
    (actual_spatial_jacobian_slot_jet F x hf a i).fderiv]
  exact congrArg (fun v : SpaceModel=>v a)
    ((hf.isSymmSndFDerivAt (by simp)) (endUnitAxis i) (endUnitAxis k))

theorem actual_native_spatial_axis_partial_sub
    (u v : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    normCutSpatialPartial (fun y=>u y-v y) x i=
      normCutSpatialPartial u x i-normCutSpatialPartial v x i := by
  have Q := (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
  change fderiv ℝ (u-v) x (endUnitAxis i)=_
  rw [Q]
  rfl

theorem actual_spatial_adjugate_partial_cyclic
    (J : SpaceModel→SpinRealMatrix) (x : SpaceModel)
    (d : ∀ a b,DifferentiableAt ℝ (fun y=>J y a b) x)
    (i a b : Ix3) :
    let K := fun r s=>J x r s
    let D := fun r s=>normCutSpatialPartial (fun y=>J y r s) x i
    let A := actualSpatialNext a
    let B := actualSpatialPrev a
    let C := actualSpatialNext b
    let E := actualSpatialPrev b
    normCutSpatialPartial (fun y=>(J y).adjugate a b) x i=
      D C A*K E B+K C A*D E B-(D C B*K E A+K C B*D E A) := by
  dsimp only
  let A := actualSpatialNext a
  let B := actualSpatialPrev a
  let C := actualSpatialNext b
  let E := actualSpatialPrev b
  let u := fun y=>J y C A*J y E B
  let v := fun y=>J y C B*J y E A
  have hd : (fun y=>(J y).adjugate a b)=(fun y=>u y-v y) :=
    funext (fun y=>actual_spatial_positive_adjugate_cyclic (J y) a b)
  rw [hd,actual_native_spatial_axis_partial_sub u v x i ((d C A).mul (d E B))
    ((d C B).mul (d E A))]
  have R := actual_native_spin_scalar_axis_mul (fun y=>J y C A) (fun y=>J y E B) x i (d C A) (d E B)
  have S := actual_native_spin_scalar_axis_mul (fun y=>J y C B) (fun y=>J y E A) x i (d C B) (d E A)
  change normCutSpatialPartial u x i-normCutSpatialPartial v x i=_
  rw [R,S]

theorem actual_spatial_general_Piola_columns
    (J : SpaceModel→SpinRealMatrix) (x : SpaceModel)
    (d : ∀ a b,DifferentiableAt ℝ (fun y=>J y a b) x)
    (mix : ∀ i k a,normCutSpatialPartial (fun y=>J y a k) x i=
      normCutSpatialPartial (fun y=>J y a i) x k) (j : Ix3) :
    (∑ i : Ix3,normCutSpatialPartial (fun y=>(J y).adjugate i j) x i)=0 := by
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  have m01 := mix 0 1
  have m02 := mix 0 2
  have m12 := mix 1 2
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero,
    actual_spatial_adjugate_partial_cyclic J x d]
  fin_cases j <;>
    simp [actualSpatialNext,actualSpatialPrev,m01,m02,m12] <;> ring

theorem actual_spatial_transition_Piola
    (F : SpaceModel→SpaceModel) (x : SpaceModel) (hf : ContDiffAt ℝ 2 F x) (j : Ix3) :
    (∑ i : Ix3,normCutSpatialPartial (fun y=>(actualSpatialJacobian F y).adjugate i j) x i)=0 :=
  actual_spatial_general_Piola_columns (actualSpatialJacobian F) x
    (fun a b=>(actual_spatial_jacobian_slot_jet F x hf a b).differentiableAt)
    (actual_spatial_jacobian_mixed_jet F x hf) j

#print axioms actual_spatial_positive_adjugate_cyclic
#print axioms actual_spatial_jacobian_mixed_jet
#print axioms actual_spatial_transition_Piola
end
end EMClassification.Tod3.SpinClifford

