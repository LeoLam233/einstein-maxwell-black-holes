import integration_tod3.StationaryActualCoordinateCurvatureAlgebra
import integration_tod3.StationaryMixedActualJet
import integration_tod3.StationaryActualConformalChart

/-! True first and mixed second chart derivatives, product and
matrix inverse rules used in nonlinear coordinate covariance. -/
namespace EMClassification.Tod3.ChartCovariance
open Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def matrixChartPartial (M : SpaceTimeModel→Mat) (x : SpaceTimeModel) (i : Ix4) : Mat :=
  Matrix.of (fun a b=>chartPartial (fun y=>M y a b) x i)

def actualChartJacobian (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) : Mat :=
  Matrix.of (fun a i=>chartPartial (fun y=>f y a) x i)

theorem actual_axis_jacobian (f : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel) (h : DifferentiableAt ℝ f x) (a i : Ix4) :
    actualChartJacobian f x a i=(fderiv ℝ f x (eAxis i)) a := by
  let L : SpaceTimeModel→L[ℝ] ℝ := axisRead a
  have hD := L.hasFDerivAt.comp x h.hasFDerivAt
  change HasFDerivAt (fun y=>L (f y)) _ x at hD
  change chartPartial (fun y=>L (f y)) x i=_
  unfold chartPartial
  rw [hD.fderiv]
  rfl

theorem actual_scalarChartPartial_comp (f : SpaceTimeModel→SpaceTimeModel)
    (q : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i : Ix4)
    (hf : DifferentiableAt ℝ f x) (hq : DifferentiableAt ℝ q (f x)) :
    chartPartial (fun y=>q (f y)) x i=
      ∑ a,actualChartJacobian f x a i*chartPartial q (f x) a := by
  have d := hq.hasFDerivAt.comp x hf.hasFDerivAt
  change chartPartial (q ∘ f) x i=_
  unfold chartPartial
  rw [d.fderiv]
  change (fderiv ℝ q (f x)) ((fderiv ℝ f x) (eAxis i))=_
  have V := sum_smul_eAxis ((fderiv ℝ f x) (eAxis i))
  rw [←V]
  simp only [map_sum,map_smul,smul_eq_mul,actual_axis_jacobian f x hf]

theorem actual_scalarChartPartial_second_symm (q : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (h : ContDiffAt ℝ 2 q x) (i j : Ix4) :
    chartPartial (fun y=>chartPartial q y j) x i=
      chartPartial (fun y=>chartPartial q y i) x j := by
  let D := fderiv ℝ (fderiv ℝ q) x
  have R : DifferentiableAt ℝ (fderiv ℝ q) x :=
    (h.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have read (d a : Ix4) :
      chartPartial (fun y=>chartPartial q y a) x d=D (eAxis d) (eAxis a) := by
    let K : (SpaceTimeModel→L[ℝ] ℝ)→L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eAxis a)
    have A := K.hasFDerivAt.comp x R.hasFDerivAt
    change HasFDerivAt (fun y=>K (fderiv ℝ q y)) _ x at A
    change (fderiv ℝ (fun y=>K (fderiv ℝ q y)) x) (eAxis d)=_
    rw [A.fderiv]
    rfl
  rw [read,read]
  exact (h.isSymmSndFDerivAt (by simp)) _ _

theorem actual_matrixChartPartial_smul_const (M : SpaceTimeModel→Mat)
    (x : SpaceTimeModel) (i : Ix4) (b : ℝ)
    (hM : ∀ a c,DifferentiableAt ℝ (fun y=>M y a c) x) :
    matrixChartPartial (fun y=>b • M y) x i=b • matrixChartPartial M x i := by
  ext a c
  change chartPartial (fun y=>b*M y a c) x i=b*chartPartial (fun y=>M y a c) x i
  have L := (hM a c).hasFDerivAt.const_mul b
  unfold chartPartial
  rw [L.fderiv]
  rfl

theorem actual_matrixChartPartial_mul (A B : SpaceTimeModel→Mat)
    (x : SpaceTimeModel) (i : Ix4)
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

theorem actual_matrixChartPartial_inv (A : SpaceTimeModel→Mat) (x : SpaceTimeModel) (i : Ix4)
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
    change chartPartial (fun y=>(A y*(A y)⁻¹) a b) x i=0
    unfold chartPartial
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
end EMClassification.Tod3.ChartCovariance

