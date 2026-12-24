import C30RTod5TheSameNativeAngularDivergenceUnderAConvexScalarCompositionHasItsExactDriftDefect
import C30RTod5TheActualCompactAdjointWeakIdentityIsTheSameDistributionalIntegralOfTheTrueAngularDivergenceR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff BigOperators
open Tod3.Recovery
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E₂" => LabelPlane
local notation "∂₀" => c30rTod5EuclideanAngularDerivative

/-- The physical drift error is pointwise bounded by ε times the true
divergence of its own zeroth-order current. There is no favorable sign
assumed for this drift or for the original signed solution. -/
theorem c30rTod5_the_same_signed_angular_solution_under_convex_absolute_regularization_pays_its_exact_one_sided_drift_error
    (O:Set E₂)(oo:IsOpen O)(a:Fin 2→Fin 2→E₂→ℝ)(b:Fin 2→E₂→ℝ)
    (as:∀i j,ContDiffOn ℝ ∞ (a i j) O)(bs:∀i,ContDiffOn ℝ ∞ (b i) O)
    (u:E₂→ℝ)(us:ContDiffOn ℝ ∞ u O)(x:E₂)(X:x∈O)
    (ps:∀v:Fin 2→ℝ,0≤∑i,∑j,a i j x*v i*v j)
    (pde:c30rTod5ActualAngularNativeDivergenceOperator a b u x=0)
    (ε:ℝ)(εp:0<ε) :
    (-ε)*|∑i,∂₀ i (b i) x|≤
      c30rTod5ActualAngularNativeDivergenceOperator a b (c30rTod5AngularAbsRegularization ε∘u) x := by
  classical
  let F:=c30rTod5AngularAbsRegularization ε
  let G:=fun y=>y/F y
  let Q:=fun y=>ε^2/(F y)^3
  let P:=fun i (y:E₂)=>∑j:Fin 2,a i j y*∂₀ j u y
  let B:=∑i:Fin 2,∂₀ i (b i) x
  have fd(y:ℝ):HasDerivAt F (G y) y:=
    (c30rTod5_positive_angular_regularization_has_its_exact_convex_second_derivative_and_zeroth_order_error ε y εp).1
  have fdd(y:ℝ):HasDerivAt G (Q y) y:=
    (c30rTod5_positive_angular_regularization_has_its_exact_convex_second_derivative_and_zeroth_order_error ε y εp).2.1
  have qp:0≤Q (u x):=
    (c30rTod5_positive_angular_regularization_has_its_exact_convex_second_derivative_and_zeroth_order_error ε (u x) εp).2.2.1
  have defect:0≤F (u x)-u x*G (u x) ∧ F (u x)-u x*G (u x)≤ε:=
    (c30rTod5_positive_angular_regularization_has_its_exact_convex_second_derivative_and_zeroth_order_error ε (u x) εp).2.2.2.1
  have ud(y:E₂)(Y:y∈O):DifferentiableAt ℝ u y:=((us.contDiffAt (oo.mem_nhds Y)).differentiableAt (by simp))
  have Ps(i:Fin 2):ContDiffAt ℝ ∞ (P i) x:=by
    have ux:=us.contDiffAt (oo.mem_nhds X)
    apply ContDiffAt.sum
    intro j _
    exact ((as i j).contDiffAt (oo.mem_nhds X)).mul
      ((ux.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)
  have chain:=c30rTod5_an_actual_angular_divergence_under_scalar_composition_has_its_exact_second_order_energy_and_zeroth_order_drift_error
    O oo knActualAngularAxis a b u ud x X F G Q fd fdd
    (fun i=>(Ps i).differentiableAt (by simp))
    (fun i=>((bs i).contDiffAt (oo.mem_nhds X)).differentiableAt (by simp))
  change c30rTod5ActualAngularNativeDivergenceOperator a b (F∘u) x=
    G (u x)*c30rTod5ActualAngularNativeDivergenceOperator a b u x+Q (u x)*(∑i:Fin 2,∂₀ i u x*P i x)+
      (F (u x)-u x*G (u x))*B at chain
  have S:0≤∑i:Fin 2,∂₀ i u x*P i x:=by
    have eq:(∑i:Fin 2,∂₀ i u x*P i x)=∑i:Fin 2,∑j:Fin 2,a i j x*∂₀ i u x*∂₀ j u x:=by
      apply Finset.sum_congr rfl
      intro i _
      rw [show P i x=∑j:Fin 2,a i j x*∂₀ j u x from rfl,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [eq]
    exact ps (fun i=>∂₀ i u x)
  change (-ε)*|B|≤c30rTod5ActualAngularNativeDivergenceOperator a b (F∘u) x
  rw [chain,pde,mul_zero,zero_add]
  calc
    _≤ (-(F (u x)-u x*G (u x)))*|B|:=
      mul_le_mul_of_nonneg_right (neg_le_neg defect.2) (abs_nonneg _)
    _=(F (u x)-u x*G (u x))*(-|B|):=by ring
    _≤(F (u x)-u x*G (u x))*B:=mul_le_mul_of_nonneg_left (neg_abs_le _) defect.1
    _≤_:=le_add_of_nonneg_left (mul_nonneg qp S)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_signed_angular_solution_under_convex_absolute_regularization_pays_its_exact_one_sided_drift_error