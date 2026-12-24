import integration_tod3.RestActualQuantitativePhysicalLog
import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_R5

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restActualPureMonopole (μ : ℝ) (x : SpaceModel) : ℝ := μ*‖x‖⁻¹
def restActualCriticalRemainder
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (i : RestPhysicalComponent) : SpaceModel→ℝ :=
  fun x=>C.state τ i x-restActualPureMonopole (actualRestCriticalCoefficient
    (restOuterFilledTail L.radius (C.state τ i))) x

theorem rest_actual_pure_monopole_same_normal_Newton
    (μ : ℝ) (x : SpaceModel) (hx : x≠0) :
    restActualPureMonopole μ x=(-μ/graphNewtonScale)*graphNewtonPotential x := by
  have R : 0<‖x‖ := norm_pos_iff.mpr hx
  have G : 0<graphNewtonScale := by unfold graphNewtonScale; positivity
  have power : (graphNewtonQ x)^(-(1/2):ℝ)=‖x‖⁻¹ := by
    rw [graphNewtonQ_norm,←Real.rpow_natCast,←Real.rpow_mul R.le]
    norm_num [Real.rpow_neg_one]
  unfold restActualPureMonopole graphNewtonPotential
  rw [power]
  field_simp [G.ne']

theorem rest_actual_pole_smooth_on_nonzero
    (μ : ℝ) (x : SpaceModel) (hx : x≠0) :
    ContDiffAt ℝ ∞ (restActualPureMonopole μ) x := by
  have E : ContDiffAt ℝ ∞ (fun y : SpaceModel=>‖y‖) x := contDiffAt_norm ℝ hx
  exact contDiffAt_const.mul (E.inv (norm_ne_zero_iff.mpr hx))

theorem rest_actual_same_Newton_Hessian_trace_in_ordinary_chart
    (x : SpaceModel) (hx : x≠0) :
    graphCoreLaplacian graphNewtonPotential x=0 := by
  have E (i : Ix3) : graphDir (endUnitAxis i) graphNewtonPotential=ᶠ[𝓝 x] (fun y=>graphNewtonGradient y i) :=
    ((isClosed_singleton (x:=(0:SpaceModel))).isOpen_compl.eventually_mem hx).mono
      (fun y hy=>actualGraphNewtonPotential_first y i hy)
  have S (i : Ix3) : graphCoreHessian graphNewtonPotential x i i=graphNewtonHessian x i i := by
    change fderiv ℝ (graphDir (endUnitAxis i) graphNewtonPotential) x (endUnitAxis i)=_
    rw [(E i).fderiv_eq]
    exact actualGraphNewtonGradient_second x i i hx
  unfold graphCoreLaplacian
  simp only [S,graphNewtonHessian_trace_off_center x hx]

theorem rest_actual_pole_gradient_exact
    (μ : ℝ) (x : SpaceModel) (hx : x≠0) (i : Ix3) :
    graphDir (endUnitAxis i) (restActualPureMonopole μ) x= -μ*‖x‖^(-3:ℝ)*x i := by
  have R : 0<‖x‖ := norm_pos_iff.mpr hx
  have G : 0<graphNewtonScale := by unfold graphNewtonScale; positivity
  have s : DifferentiableAt ℝ graphNewtonPotential x :=
    ((actualGraphNewtonQ_rpow x 0 (-(1/2):ℝ) hx).const_mul (-graphNewtonScale)).differentiableAt
  have H : restActualPureMonopole μ=ᶠ[𝓝 x] (fun y=>(-μ/graphNewtonScale)*graphNewtonPotential y) :=
    ((isClosed_singleton (x:=(0:SpaceModel))).isOpen_compl.eventually_mem hx).mono
      (fun y hy=>rest_actual_pure_monopole_same_normal_Newton μ y hy)
  have D := s.hasFDerivAt.const_mul (-μ/graphNewtonScale)
  unfold graphDir
  rw [H.fderiv_eq,D.fderiv,smul_apply,smul_eq_mul,actualGraphNewtonPotential_first x i hx]
  unfold graphNewtonGradient
  rw [graphNewtonQ_norm,←Real.rpow_natCast,←Real.rpow_mul R.le,
    show ((2:ℕ):ℝ)*(-(3/2):ℝ)= -3 by norm_num]
  field_simp [G.ne']

theorem rest_actual_pole_harmonic_on_nonzero
    (μ : ℝ) (x : SpaceModel) (hx : x≠0) :
    graphCoreLaplacian (restActualPureMonopole μ) x=0 := by
  let O : Set SpaceModel := ({(0:SpaceModel)}ᶜ)
  have Oo : IsOpen O := isClosed_singleton.isOpen_compl
  let G (a : Ix3) (y : SpaceModel) : ℝ := (-μ*‖y‖^(-3:ℝ))*y a
  have E (a : Ix3) : graphDir (endUnitAxis a) (restActualPureMonopole μ)=ᶠ[𝓝 x]G a :=
    (Oo.eventually_mem hx).mono (fun y hy=>rest_actual_pole_gradient_exact μ y hy a)
  have G' (i : Ix3) : G i=ᶠ[𝓝 x](fun y=>(-μ/graphNewtonScale)*graphNewtonGradient y i) := by
    have G0 : 0<graphNewtonScale := by unfold graphNewtonScale; positivity
    apply (Oo.eventually_mem hx).mono
    intro y hy
    have r : 0<‖y‖ := norm_pos_iff.mpr hy
    change (-μ*‖y‖^(-3:ℝ))*y i=(-μ/graphNewtonScale)*(graphNewtonScale*(graphNewtonQ y)^(-(3/2):ℝ)*y i)
    rw [graphNewtonQ_norm,←Real.rpow_natCast,←Real.rpow_mul r.le,
      show ((2:ℕ):ℝ)*(-(3/2):ℝ)= -3 by norm_num]
    field_simp [G0.ne']
  have H (a : Ix3) :
      graphCoreHessian (restActualPureMonopole μ) x a a=(-μ/graphNewtonScale)*graphNewtonHessian x a a := by
    have c : DifferentiableAt ℝ (fun y=>graphNewtonGradient y a) x := by
      unfold graphNewtonGradient
      exact (((actualGraphNewtonQ_rpow x 0 (-(3/2):ℝ) hx).differentiableAt).const_mul _).mul
        (PiLp.proj 2 (fun _ : Ix3=>ℝ) a).differentiableAt
    change fderiv ℝ (graphDir (endUnitAxis a) (restActualPureMonopole μ)) x (endUnitAxis a)=_
    rw [((E a).trans (G' a)).fderiv_eq,(c.hasFDerivAt.const_mul (-μ/graphNewtonScale)).fderiv,
      smul_apply,smul_eq_mul,actualGraphNewtonGradient_second x a a hx]
  unfold graphCoreLaplacian
  simp only [H,←Finset.mul_sum,graphNewtonHessian_trace_off_center x hx,mul_zero]

#print axioms rest_actual_pure_monopole_same_normal_Newton
#print axioms rest_actual_pole_smooth_on_nonzero
#print axioms rest_actual_pole_gradient_exact
#print axioms rest_actual_pole_harmonic_on_nonzero
end
end EMClassification.Tod3.RestHarmonic
