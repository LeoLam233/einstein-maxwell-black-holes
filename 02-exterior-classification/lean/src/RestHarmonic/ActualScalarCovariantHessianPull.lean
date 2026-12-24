import integration_tod3.RestActualScalarWaveDensity
import integration_tod3.StationaryActualConformalChart

/-! Scalar Hessian naturality uses the true nonlinear Jacobian.
The two Hessians of the coordinate change cancel against the
inhomogeneous term of the very same Levi-Civita connection. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 ChartCovariance StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_Christoffel_Jacobian_push
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hf : ContDiffAt ℝ 2 f x) (jU : IsUnit (actualChartJacobian f x).det)
    (hG : MetricConnectionAt g (f x)) (gU : IsUnit (g (f x)).det)
    (gD : ∀ a b,DifferentiableAt ℝ (fun y=>g y a b) (f x))
    (i j a : Ix4) :
    let J := actualChartJacobian f x
    (∑ k : Ix4,J a k*christoffel (actualCoordinatePull f g) x k i j)=
      (∑ b : Ix4,∑ c : Ix4,J b i*J c j*christoffel g (f x) a b c)+
        chartPartial (fun y=>actualChartJacobian f y a j) x i := by
  let J := actualChartJacobian f x
  let D := matrixChartPartial (actualChartJacobian f) x i
  let C := oldConnectionInNewDirections f g x i
  have G := actual_coordinate_Christoffel_gauge g f x hf jU hG gU gD i
  have H : J*connectionSlots (actualCoordinatePull f g) x i=C*J+D := by
    rw [G]
    change J*(J⁻¹*C*J+J⁻¹*D)=C*J+D
    calc
      _=(J*J⁻¹)*C*J+(J*J⁻¹)*D := by noncomm_ring
      _=_ := by rw [Matrix.mul_nonsing_inv _ jU,one_mul,one_mul]
  have E := congrArg (fun M : Mat=>M a j) H
  change (J*connectionSlots (actualCoordinatePull f g) x i) a j=(C*J+D) a j at E
  rw [Matrix.mul_apply,Matrix.add_apply,Matrix.mul_apply] at E
  change (∑ k : Ix4,J a k*christoffel (actualCoordinatePull f g) x k i j)=_
  refine E.trans ?_
  congr 1
  unfold C oldConnectionInNewDirections
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _=>Finset.sum_congr rfl (fun c _=>by
    change J b i*christoffel g (f x) a b c*J c j=_
    ring))

theorem rest_actual_written_ordinary_scalar_second_chain
    (f : SpaceTimeModel→SpaceTimeModel) (u : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u (f x))
    (i j : Ix4) :
    let J := actualChartJacobian f x
    chartPartial (fun y=>chartPartial (u ∘ f) y j) x i=
      (∑ b : Ix4,∑ a : Ix4,J b i*J a j*chartPartial (fun y=>chartPartial u y a) (f x) b)+
        ∑ a : Ix4,chartPartial (fun y=>actualChartJacobian f y a j) x i*chartPartial u (f x) a := by
  let J := actualChartJacobian f
  let U := fun a y=>chartPartial u y a
  have df := hf.differentiableAt (by norm_num)
  have du (a : Ix4) : DifferentiableAt ℝ (U a) (f x) :=
    ((((hu.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const) :
      ContDiffAt ℝ 1 (U a) (f x))).differentiableAt one_ne_zero
  have hJ (a : Ix4) := actual_chartJacobian_slot_C2 f x hf a j
  have E : (fun y=>chartPartial (u ∘ f) y j)=ᶠ[𝓝 x](fun y=>∑ a : Ix4,J y a j*U a (f y)) := by
    filter_upwards [hf.eventually (by norm_num),
      df.continuousAt.eventually (hu.eventually (by norm_num))] with y fy d
    exact actual_scalarChartPartial_comp f u y j (fy.differentiableAt (by simp)) (d.differentiableAt (by simp))
  have R : chartPartial (fun y=>chartPartial (u ∘ f) y j) x i=
      chartPartial (fun y=>∑ a : Ix4,J y a j*U a (f y)) x i := by
    change (fderiv ℝ (fun y=>chartPartial (u ∘ f) y j) x) (eAxis i)=
      (fderiv ℝ (fun y=>∑ a : Ix4,J y a j*U a (f y)) x) (eAxis i)
    rw [E.fderiv_eq]
  have d (a : Ix4) :
      chartPartial (fun y=>J y a j*U a (f y)) x i=
        chartPartial (fun y=>J y a j) x i*U a (f x)+J x a j*chartPartial (fun y=>U a (f y)) x i := by
    unfold chartPartial
    have HD := ((hJ a).hasFDerivAt.mul ((du a).comp x df).hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>J y a j*U a (f y)) x=_ at HD
    rw [HD]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change J x a j*(fderiv ℝ (fun y=>U a (f y)) x) (eAxis i)+
      U a (f x)*(fderiv ℝ (fun y=>J y a j) x) (eAxis i)=_
    ring
  rw [R,actual_partial_fun_sum (fun a y=>J y a j*U a (f y)) x i (fun a=>(hJ a).mul ((du a).comp x df))]
  have dt (a : Ix4) := actual_scalarChartPartial_comp f (U a) x i df (du a)
  simp_rw [d,dt]
  rw [Finset.sum_add_distrib,add_comm]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _=>Finset.sum_congr rfl (fun a _=>by ring))

theorem rest_actual_written_covariant_scalar_hessian_pull
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (u : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u (f x))
    (jU : IsUnit (actualChartJacobian f x).det) (hG : MetricConnectionAt g (f x))
    (gU : IsUnit (g (f x)).det) (gD : ∀ a b,DifferentiableAt ℝ (fun y=>g y a b) (f x))
    (i j : Ix4) :
    let J := actualChartJacobian f x
    restWrittenScalarCovariantHessian (actualCoordinatePull f g) (u ∘ f) x i j=
      ∑ a : Ix4,∑ b : Ix4,J a i*J b j*restWrittenScalarCovariantHessian g u (f x) a b := by
  let J := actualChartJacobian f x
  let D := fun a=>chartPartial u (f x) a
  let h := fun i j=>chartPartial (fun y=>chartPartial u y j) (f x) i
  let G := actualCoordinatePull f g
  let R := fun a=>chartPartial (fun y=>actualChartJacobian f y a j) x i
  let T := fun a=>∑ b : Ix4,∑ c : Ix4,J b i*J c j*christoffel g (f x) a b c
  have first (a : Ix4) : chartPartial (u ∘ f) x a=∑ k : Ix4,J k a*D k :=
    actual_scalarChartPartial_comp f u x a (hf.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))
  have H := rest_actual_written_ordinary_scalar_second_chain f u x hf hu i j
  have E : (∑ k : Ix4,christoffel G x k i j*chartPartial (u ∘ f) x k)=
      (∑ a : Ix4,T a*D a)+(∑ a : Ix4,R a*D a) := by
    simp only [first,Finset.mul_sum]
    rw [Finset.sum_comm,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _=>?_ )
    have A := rest_actual_Christoffel_Jacobian_push g f x hf jU hG gU gD i j a
    change (∑ k : Ix4,J a k*christoffel G x k i j)=T a+R a at A
    rw [←add_mul,←A,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _=>by ring)
  unfold restWrittenScalarCovariantHessian
  rw [H,E]
  change (∑ a : Ix4,∑ b : Ix4,J a i*J b j*h a b)+(∑ a : Ix4,R a*D a)-
    ((∑ a : Ix4,T a*D a)+(∑ a : Ix4,R a*D a))=
    ∑ a : Ix4,∑ b : Ix4,J a i*J b j*(h a b-∑ k : Ix4,christoffel g (f x) k a b*D k)
  have C : (∑ a : Ix4,T a*D a)=
      ∑ a : Ix4,∑ b : Ix4,J a i*J b j*(∑ k : Ix4,christoffel g (f x) k a b*D k) := by
    unfold T
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _=>?_ )
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _=>Finset.sum_congr rfl (fun k _=>by ring))
  rw [C]
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

#print axioms rest_actual_Christoffel_Jacobian_push
#print axioms rest_actual_written_ordinary_scalar_second_chain
#print axioms rest_actual_written_covariant_scalar_hessian_pull
end
end EMClassification.Tod3.RestHarmonic
