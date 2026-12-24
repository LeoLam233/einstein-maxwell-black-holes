import TOD6_ACTUAL_STATIONARY_FLIGHT
import TOD6_HORIZON_FUTURE_LIMIT_R4

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Differentiation of the exact exponential equivariance reads the
true metric on the two parameter families. This is applied before
taking the longitudinal/screen limit, so no operator convergence
is required of the growing isometries. -/
theorem horizon_pullback_from_exact_equivariance
    (g h : E → E →L[ℝ] E →L[ℝ] ℝ)
    (W V : X → E) (F : E → E) (R : X →L[ℝ] X) (x : X)
    (hGerm : W =ᶠ[𝓝 x] F ∘ V ∘ R)
    (hV : DifferentiableAt ℝ V (R x)) (hF : DifferentiableAt ℝ F (V (R x)))
    (hIso : ∀ u v, h (F (V (R x))) (fderiv ℝ F (V (R x)) u)
      (fderiv ℝ F (V (R x)) v) = g (V (R x)) u v) :
    ∀ a b, h (W x) (fderiv ℝ W x a) (fderiv ℝ W x b) =
      g (V (R x)) (fderiv ℝ V (R x) (R a)) (fderiv ℝ V (R x) (R b)) := by
  intro a b
  have hD := hF.hasFDerivAt.comp x (hV.hasFDerivAt.comp x R.hasFDerivAt)
  have hEq : W x = F (V (R x)) := hGerm.self_of_nhds
  rw [hEq,hGerm.fderiv_eq,hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  exact hIso _ _

end
end EMClassification
#print axioms EMClassification.horizon_pullback_from_exact_equivariance

