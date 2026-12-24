import integration_tod3.SpinActualSpatialChartCurvatureAlgebra
import integration_tod3.SpinActualNativeSpinCurrent

/-! True first and mixed second chart derivatives, product and
matrix inverse rules used in nonlinear coordinate covariance. -/
namespace EMClassification.Tod3.SpatialChartCovariance
open Filter Set SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def axisRead (i : Ix3) : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i

theorem actual_partial_fun_sum (u : Ix3→SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (d : ∀ j,DifferentiableAt ℝ (u j) x) :
    normCutSpatialPartial (fun y=>∑ j,u j y) x i=∑ j,normCutSpatialPartial (u j) x i := by
  have X := (HasFDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun j _=>(d j).hasFDerivAt)).fderiv
  change (fderiv ℝ (fun y=>∑ j,u j y) x) (endUnitAxis i)=
    ∑ j,(fderiv ℝ (u j) x) (endUnitAxis i)
  rw [X,sum_apply]

theorem actual_written_partial_mul (f g : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (F : DifferentiableAt ℝ f x) (G : DifferentiableAt ℝ g x) :
    normCutSpatialPartial (fun y=>f y*g y) x i=
      normCutSpatialPartial f x i*g x+f x*normCutSpatialPartial g x i :=
  actual_native_spin_scalar_axis_mul f g x i F G

theorem actual_normCutSpatialPartial_of_C2 (p : SpaceModel→ℝ) (x : SpaceModel)
    (P : ContDiffAt ℝ 2 p x) (i : Ix3) :
    DifferentiableAt ℝ (fun y=>normCutSpatialPartial p y i) x :=
  ((P.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

def matrixChartPartial (M : SpaceModel→Mat) (x : SpaceModel) (i : Ix3) : Mat :=
  Matrix.of (fun a b=>normCutSpatialPartial (fun y=>M y a b) x i)

def actualChartJacobian (f : SpaceModel→SpaceModel) (x : SpaceModel) : Mat :=
  Matrix.of (fun a i=>normCutSpatialPartial (fun y=>f y a) x i)

theorem actual_axis_jacobian (f : SpaceModel→SpaceModel)
    (x : SpaceModel) (h : DifferentiableAt ℝ f x) (a i : Ix3) :
    actualChartJacobian f x a i=(fderiv ℝ f x (endUnitAxis i)) a := by
  let L : SpaceModel→L[ℝ] ℝ := axisRead a
  have hD := L.hasFDerivAt.comp x h.hasFDerivAt
  change HasFDerivAt (fun y=>L (f y)) _ x at hD
  change normCutSpatialPartial (fun y=>L (f y)) x i=_
  unfold normCutSpatialPartial
  rw [hD.fderiv]
  rfl

theorem actual_scalarChartPartial_comp (f : SpaceModel→SpaceModel)
    (q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (hf : DifferentiableAt ℝ f x) (hq : DifferentiableAt ℝ q (f x)) :
    normCutSpatialPartial (fun y=>q (f y)) x i=
      ∑ a,actualChartJacobian f x a i*normCutSpatialPartial q (f x) a := by
  have d := hq.hasFDerivAt.comp x hf.hasFDerivAt
  change normCutSpatialPartial (q ∘ f) x i=_
  unfold normCutSpatialPartial
  rw [d.fderiv]
  change (fderiv ℝ q (f x)) ((fderiv ℝ f x) (endUnitAxis i))=_
  have V := sum_smul_endUnitAxis ((fderiv ℝ f x) (endUnitAxis i))
  rw [←V]
  simp only [map_sum,map_smul,smul_eq_mul,actual_axis_jacobian f x hf]

theorem actual_scalarChartPartial_second_symm (q : SpaceModel→ℝ)
    (x : SpaceModel) (h : ContDiffAt ℝ 2 q x) (i j : Ix3) :
    normCutSpatialPartial (fun y=>normCutSpatialPartial q y j) x i=
      normCutSpatialPartial (fun y=>normCutSpatialPartial q y i) x j := by
  let D := fderiv ℝ (fderiv ℝ q) x
  have R : DifferentiableAt ℝ (fderiv ℝ q) x :=
    (h.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have read (d a : Ix3) :
      normCutSpatialPartial (fun y=>normCutSpatialPartial q y a) x d=D (endUnitAxis d) (endUnitAxis a) := by
    let K : (SpaceModel→L[ℝ] ℝ)→L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (endUnitAxis a)
    have A := K.hasFDerivAt.comp x R.hasFDerivAt
    change HasFDerivAt (fun y=>K (fderiv ℝ q y)) _ x at A
    change (fderiv ℝ (fun y=>K (fderiv ℝ q y)) x) (endUnitAxis d)=_
    rw [A.fderiv]
    rfl
  rw [read,read]
  exact (h.isSymmSndFDerivAt (by simp)) _ _

theorem actual_matrixChartPartial_smul_const (M : SpaceModel→Mat)
    (x : SpaceModel) (i : Ix3) (b : ℝ)
    (hM : ∀ a c,DifferentiableAt ℝ (fun y=>M y a c) x) :
    matrixChartPartial (fun y=>b • M y) x i=b • matrixChartPartial M x i := by
  ext a c
  change normCutSpatialPartial (fun y=>b*M y a c) x i=b*normCutSpatialPartial (fun y=>M y a c) x i
  have L := (hM a c).hasFDerivAt.const_mul b
  unfold normCutSpatialPartial
  rw [L.fderiv]
  rfl

theorem actual_matrixChartPartial_mul (A B : SpaceModel→Mat)
    (x : SpaceModel) (i : Ix3)
    (hA : ∀ a c,DifferentiableAt ℝ (fun y=>A y a c) x)
    (hB : ∀ a c,DifferentiableAt ℝ (fun y=>B y a c) x) :
    matrixChartPartial (fun y=>A y*B y) x i=
      matrixChartPartial A x i*B x+A x*matrixChartPartial B x i := by
  ext a c
  unfold matrixChartPartial
  simp only [Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [actual_partial_fun_sum (fun j y=>A y a j*B y j c) x i
    (fun j=>(hA a j).mul (hB j c)),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t _
  exact actual_written_partial_mul _ _ x i (hA a t) (hB t c)

theorem actual_matrixChartPartial_inv (A : SpaceModel→Mat) (x : SpaceModel) (i : Ix3)
    (hA : ∀ a c,DifferentiableAt ℝ (fun y=>A y a c) x)
    (hQ : ∀ a c,DifferentiableAt ℝ (fun y=>((A y)⁻¹) a c) x)
    (hUnit : ∀ᶠ y in 𝓝 x,IsUnit (A y).det) :
    matrixChartPartial (fun y=>(A y)⁻¹) x i=
      -((A x)⁻¹*matrixChartPartial A x i*(A x)⁻¹) := by
  let P := matrixChartPartial A x i
  let Q := matrixChartPartial (fun y=>(A y)⁻¹) x i
  have eq : matrixChartPartial (fun y=>A y*(A y)⁻¹) x i=0 := by
    ext a b
    have ev : (fun y=>(A y*(A y)⁻¹) a b)=ᶠ[𝓝 x] (fun _=>(1:Mat) a b) :=
      hUnit.mono (fun y hy=>congrArg (fun A : Mat=>A a b) (Matrix.mul_nonsing_inv (A y) hy))
    change normCutSpatialPartial (fun y=>(A y*(A y)⁻¹) a b) x i=0
    unfold normCutSpatialPartial
    rw [ev.fderiv_eq]
    simp
  rw [actual_matrixChartPartial_mul A (fun y=>(A y)⁻¹) x i hA hQ] at eq
  have h : A x*Q= -(P*(A x)⁻¹) := eq_neg_of_add_eq_zero_right eq
  calc
    Q = (A x)⁻¹*(A x*Q) := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ hUnit.self_of_nhds,one_mul]
    _ = _ := by rw [h,mul_neg,mul_assoc]

#print axioms actual_scalarChartPartial_comp
#print axioms actual_scalarChartPartial_second_symm
#print axioms actual_matrixChartPartial_mul
#print axioms actual_matrixChartPartial_inv
end
end EMClassification.Tod3.SpatialChartCovariance