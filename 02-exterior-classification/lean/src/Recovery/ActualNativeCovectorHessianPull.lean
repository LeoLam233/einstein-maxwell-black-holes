import integration_tod3.RecoveryActualLapseHessianInNormalCoordinates
import integration_tod3.SpinActualNativeMetricGradientDivergence

/-! Genuine nonlinear rechart of the covariant derivative
of one physical covector. The second Jacobian term in the
ordinary derivative cancels against that of the same
Christoffel transformation. It supplies both the Killing
one-form and the original electric Hessian. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 21000000

def actualRecoveryCovectorPull (f : SpaceModel→SpaceModel) (p : SpaceModel→Tangent)
    (x : SpaceModel) : Tangent :=
  (actualChartJacobian f x).transpose.mulVec (p (f x))

def actualRecoveryCovectorJet (g : SpatialCov2) (p : SpaceModel→Tangent)
    (x : SpaceModel) : SpinRealMatrix :=
  fun i j=>actualNativeCovectorDerivative g p x i j

theorem actual_recovery_covariant_real_one_form_jet_pulls
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (p : SpaceModel→Tangent) (x : SpaceModel)
    (hf : ContDiffAt ℝ 2 f x) (hJ : IsUnit (actualChartJacobian f x).det)
    (hG : ∀ᶠ y in 𝓝 (f x),(g y).transpose=g y) (hG0 : IsUnit (g (f x)).det)
    (hGd : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) (f x))
    (pD : ∀ a,DifferentiableAt ℝ (fun y=>p y a) (f x)) :
    let J := actualChartJacobian f x
    actualRecoveryCovectorJet (actualCoordinatePull f g) (actualRecoveryCovectorPull f p) x=
      J.transpose*actualRecoveryCovectorJet g p (f x)*J := by
  intro J
  let A := actualChartJacobian f
  let G := actualCoordinatePull f g
  let P : SpaceModel→SpinRealMatrix := fun y a _=>p y a
  let B : SpaceModel→SpinRealMatrix := fun y=>(A y).transpose*P (f y)
  let U := fun i=>matrixChartPartial A x i
  let C := oldConnectionInNewDirections f g x
  let W (a : Ix3) := matrixChartPartial P (f x) a-(connectionSlots g (f x) a).transpose*P (f x)
  have hr : J*J⁻¹=1 := Matrix.mul_nonsing_inv _ hJ
  have deriv (i : Ix3) : J*connectionSlots G x i=C i*J+U i := by
    rw [actual_coordinate_Christoffel_gauge g f x hf hJ hG hG0 hGd i]
    change J*gaugeΓ J J⁻¹ (C i) (U i)=_
    unfold gaugeΓ
    rw [Matrix.mul_add,←mul_assoc J,←mul_assoc J,←mul_assoc J,hr,one_mul,one_mul]
  have cov (i : Ix3) :
      matrixChartPartial B x i-(connectionSlots G x i).transpose*B x=
        J.transpose*(∑ a : Ix3,J a i • W a) := by
    have d₁ (a b : Ix3) : DifferentiableAt ℝ (fun y=>(A y).transpose a b) x :=
      actual_chartJacobian_slot_C2 f x hf b a
    have d₂ (a b : Ix3) : DifferentiableAt ℝ (fun y=>P (f y) a b) x :=
      (pD a).comp x (hf.differentiableAt (by simp))
    have db : matrixChartPartial B x i=(U i).transpose*P (f x)+
        J.transpose*(∑ a : Ix3,J a i • matrixChartPartial P (f x) a) := by
      unfold B
      change actualNativeSpinPartialMatrix (fun y=>(A y).transpose*P (f y)) i x=_
      rw [actual_native_spin_PartialMatrix_mul (fun y=>(A y).transpose) (fun y=>P (f y)) i x d₁ d₂]
      change matrixChartPartial (fun y=>(A y).transpose) x i*P (f x)+
        J.transpose*matrixChartPartial (fun y=>P (f y)) x i=_
      rw [actual_matrixChartPartial_transpose A x i,
        actual_matrixChartPartial_comp P f x i (hf.differentiableAt (by simp)) (fun a _=>pD a)]
    have c₁ : (connectionSlots G x i).transpose*B x=(C i*J+U i).transpose*P (f x) := by
      change _*((J.transpose)*P (f x))=_
      rw [←mul_assoc,←Matrix.transpose_mul,deriv]
    have c₂ : (C i).transpose*P (f x)=
        ∑ a : Ix3,J a i • ((connectionSlots g (f x) a).transpose*P (f x)) := by
      unfold C oldConnectionInNewDirections
      simp only [Matrix.transpose_sum,Matrix.transpose_smul,Matrix.sum_mul,Matrix.smul_mul,J]
    rw [db,c₁,Matrix.transpose_add,Matrix.transpose_mul,Matrix.add_mul,mul_assoc,c₂]
    simp only [W,smul_sub,Finset.sum_sub_distrib,Matrix.mul_sub]
    abel
  ext i j
  have E := congrArg (fun M : SpinRealMatrix=>M j 0) (cov i)
  have e : (fun y=>B y j 0)=(fun y=>actualRecoveryCovectorPull f p y j) := by
    funext y
    rfl
  have ra : ∀ a b,W a b 0=actualRecoveryCovectorJet g p (f x) a b := by
    intro a b
    rfl
  rw [Matrix.sub_apply] at E
  change normCutSpatialPartial (fun y=>B y j 0) x i-
      (∑ a : Ix3,connectionSlots G x i a j*B x a 0)=
      (J.transpose*(∑ a : Ix3,J a i • W a)) j 0 at E
  have ep : ∀ a,B x a 0=actualRecoveryCovectorPull f p x a := by intro a; rfl
  simp_rw [e,ep] at E
  change actualNativeCovectorDerivative G (actualRecoveryCovectorPull f p) x i j=_
  change actualNativeCovectorDerivative G (actualRecoveryCovectorPull f p) x i j=_ at E
  rw [E]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,ra]
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero]
  ring

theorem actual_recovery_covariant_original_Hessian_same_nonlinear_pull
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (u : SpaceModel→ℝ) (x : SpaceModel)
    (hf : ContDiffAt ℝ 2 f x) (hJ : IsUnit (actualChartJacobian f x).det)
    (hG : ∀ᶠ y in 𝓝 (f x),(g y).transpose=g y) (hG0 : IsUnit (g (f x)).det)
    (hGd : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) (f x)) (uD : ContDiffAt ℝ 2 u (f x))
    (fD : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f y)
    (uD' : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ u (f y)) :
    let J := actualChartJacobian f x
    actualRecoveryCovariantHessian (actualCoordinatePull f g) (u∘f) x=
      J.transpose*actualRecoveryCovariantHessian g u (f x)*J := by
  let q := actualRecoveryLogDifferentialAxis u
  let G := actualCoordinatePull f g
  have dQ : ∀ a,DifferentiableAt ℝ (fun y=>q y a) (f x) :=
    fun a=>actual_normCutSpatialPartial_of_C2 u (f x) uD a
  have T := actual_recovery_covariant_real_one_form_jet_pulls g f q x hf hJ hG hG0 hGd dQ
  have E : actualRecoveryLogDifferentialAxis (u∘f)=ᶠ[𝓝 x]actualRecoveryCovectorPull f q := by
    filter_upwards [fD,uD'] with y fy uy
    funext i
    change normCutSpatialPartial (fun a=>u (f a)) y i=∑ a,actualChartJacobian f y a i*q (f y) a
    exact actual_scalarChartPartial_comp f u y i fy uy
  have J : actualRecoveryCovariantHessian G (u∘f) x=
      actualRecoveryCovectorJet G (actualRecoveryCovectorPull f q) x := by
    ext i j
    have z : (fun y=>actualRecoveryLogDifferentialAxis (u∘f) y j)=ᶠ[𝓝 x]
        (fun y=>actualRecoveryCovectorPull f q y j) :=
      E.mono fun y hy=>congrFun hy j
    have d := congrArg (fun B : SpaceModel→L[ℝ]ℝ=>B (endUnitAxis i)) z.fderiv_eq
    change normCutSpatialPartial (fun y=>actualRecoveryLogDifferentialAxis (u∘f) y j) x i=_
      at d
    have e := E.eq_of_nhds
    unfold actualRecoveryCovariantHessian actualRecoveryCovectorJet actualNativeCovectorDerivative
    change normCutSpatialPartial (fun y=>actualRecoveryLogDifferentialAxis (u∘f) y j) x i-
       (∑ k : Ix3,actualNativeSpinGamma G i x k j*actualRecoveryLogDifferentialAxis (u∘f) x k)=_
    rw [d,e]
    rfl
  exact J.trans T

theorem actual_recovery_covariant_original_Hessian_same_real_chart
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (u : SpaceModel→ℝ)
    (V Ω : Set SpaceModel) (O : IsOpen V) (O' : IsOpen Ω) (x : SpaceModel) (hx : x∈V)
    (F : ContDiffOn ℝ ∞ f V) (fΩ : MapsTo f V Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (hJ : IsUnit (actualChartJacobian f x).det)
    (hG : ∀ᶠ y in 𝓝 (f x),(g y).transpose=g y) (hG0 : IsUnit (g (f x)).det)
    (hGd : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) (f x)) :
    let J := actualChartJacobian f x
    actualRecoveryCovariantHessian (actualCoordinatePull f g) (u∘f) x=
      J.transpose*actualRecoveryCovariantHessian g u (f x)*J :=
  actual_recovery_covariant_original_Hessian_same_nonlinear_pull g f u x
    ((F.contDiffAt (O.mem_nhds hx)).of_le (by simp)) hJ hG hG0 hGd
    ((U.contDiffAt (O'.mem_nhds (fΩ hx))).of_le (by simp))
    ((O.eventually_mem hx).mono fun y hy=>(F.contDiffAt (O.mem_nhds hy)).differentiableAt (by simp))
    ((O.eventually_mem hx).mono fun y hy=>(U.contDiffAt (O'.mem_nhds (fΩ hy))).differentiableAt (by simp))

#print axioms actual_recovery_covariant_original_Hessian_same_real_chart
#print axioms actual_recovery_covariant_real_one_form_jet_pulls
#print axioms actual_recovery_covariant_original_Hessian_same_nonlinear_pull
end
end EMClassification.Tod3.Recovery