import TOD6_HORIZON_GENERATOR_TRUE_AUXILIARY_NULL_SPEED_NORMALIZATION_R7
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Derivative of the original auxiliary speed along a true
written affine geodesic, including the derivative of the actual
observer metric. -/
theorem horizon_actual_affine_aux_speed_derivative
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear)
    (x v : ℝ → SpaceTimeModel) (t : ℝ)
    (hA : DifferentiableAt ℝ A (x t))
    (hSym : ∀ u w, A (x t) u w = A (x t) w u)
    (hPos : 0 < A (x t) (v t) (v t))
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-chartGamma G (x t) (v t) (v t)) t) :
    HasDerivAt (fun s => Real.sqrt (A (x s) (v s) (v s)))
      ((fderiv ℝ A (x t) (v t) (v t) (v t) -
        2*A (x t) (chartGamma G (x t) (v t) (v t)) (v t)) /
        (2*Real.sqrt (A (x t) (v t) (v t)))) t := by
  let u := v t
  let Γ := chartGamma G (x t) u u
  let B := A (x t)
  let J := fderiv ℝ A (x t) u
  have hDA : HasFDerivAt A (fderiv ℝ A (x t)) (x t) := hA.hasFDerivAt
  have hM : HasDerivAt (A ∘ x) J t := HasFDerivAt.comp_hasDerivAt (l := A) (f := x) t hDA hx
  have h₁ := (hM.clm_apply hv).clm_apply hv
  have hQraw : HasDerivAt (fun s => A (x s) (v s) (v s))
      (J u u + B (-Γ) u + B u (-Γ)) t := by
    simpa only [Function.comp_apply,add_apply,J,B,u,Γ] using h₁
  have hEq : J u u + B (-Γ) u + B u (-Γ) = J u u - 2*B Γ u := by
    have hs : B u (-Γ) = B (-Γ) u := hSym _ _
    rw [hs,map_neg,neg_apply]
    ring
  have hQ : HasDerivAt (fun s => A (x s) (v s) (v s)) (J u u - 2 * B Γ u) t :=
    hEq ▸ hQraw
  have hS : HasDerivAt Real.sqrt (1/(2*Real.sqrt (B u u))) (B u u) :=
    Real.hasDerivAt_sqrt hPos.ne'
  have hRes := hS.scomp t hQ
  have hRes' : HasDerivAt (fun s => Real.sqrt (A (x s) (v s) (v s)))
      ((J u u - 2*B Γ u)*(1/(2*Real.sqrt (B u u)))) t := hRes
  have hAlgebra : (J u u - 2*B Γ u)*(1/(2*Real.sqrt (B u u))) =
      (J u u - 2*B Γ u)/(2*Real.sqrt (B u u)) := by rw [one_div,div_eq_mul_inv]
  exact hAlgebra ▸ hRes'

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_aux_speed_derivative
