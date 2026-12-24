import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At almost every differentiability point of the original
Lipschitz supersolution, the logarithmic gradient used by the
bounded supersolution proof is the exact chain-rule gradient. -/
theorem horizon_log_gradient {v : E → ℝ} {x : E} (hv : DifferentiableAt ℝ v x)
    {τ m : ℝ} (hu : 0 < v x+τ) (hm : 0 < m+τ) (d : E) :
    fderiv ℝ (fun y => Real.log ((m+τ)/(v y+τ))) x d =
      -(fderiv ℝ v x d)/(v x+τ) := by
  let F := fun y : E => v y + τ
  have hF : HasFDerivAt F (fderiv ℝ v x) x := hv.hasFDerivAt.add_const τ
  have hLog := (Real.hasDerivAt_log hu.ne').comp_hasFDerivAt x hF
  have hExp : (fun y => Real.log ((m+τ)/F y)) =ᶠ[𝓝 x]
      (fun y => Real.log (m+τ) - Real.log (F y)) := by
    filter_upwards [hF.continuousAt.eventually (Ioi_mem_nhds hu)] with y hy
    exact Real.log_div hm.ne' hy.ne'
  have hDeriv := ((hasFDerivAt_const (Real.log (m+τ)) x).sub hLog).congr_of_eventuallyEq hExp
  change fderiv ℝ (fun y => Real.log ((m+τ)/F y)) x d = _
  rw [hDeriv.fderiv]
  change 0 - (F x)⁻¹ * fderiv ℝ v x d = _
  change 0 - (v x+τ)⁻¹ * fderiv ℝ v x d = _
  rw [div_eq_mul_inv]
  ring

/-- The regularized test quotient retains the differentiated
cutoff and the exact derivative from the same scalar v. -/
theorem horizon_log_test_quotient_derivative {v ψ : E → ℝ} {x : E}
    (hv : DifferentiableAt ℝ v x) (hψ : DifferentiableAt ℝ ψ x)
    {τ : ℝ} (hu : v x+τ ≠ 0) (d : E) :
    fderiv ℝ (fun y => ψ y/(v y+τ)) x d =
      fderiv ℝ ψ x d/(v x+τ) - ψ x*fderiv ℝ v x d/(v x+τ)^2 := by
  let F := fun y : E => v y+τ
  have hF : HasFDerivAt F (fderiv ℝ v x) x := hv.hasFDerivAt.add_const τ
  have hInv := (hasDerivAt_inv hu).comp_hasFDerivAt x hF
  have h := hψ.hasFDerivAt.mul hInv
  change fderiv ℝ (fun y => ψ y/(F y)) x d = _
  simp_rw [div_eq_mul_inv]
  change fderiv ℝ (ψ * ((fun y : ℝ => y⁻¹) ∘ F)) x d = _
  rw [h.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply]
  change _ = fderiv ℝ ψ x d * (F x)⁻¹ - ψ x*fderiv ℝ v x d*((F x)^2)⁻¹
  dsimp only [F]
  field_simp
  ring

end
end EMClassification
#print axioms EMClassification.horizon_log_gradient
#print axioms EMClassification.horizon_log_test_quotient_derivative
