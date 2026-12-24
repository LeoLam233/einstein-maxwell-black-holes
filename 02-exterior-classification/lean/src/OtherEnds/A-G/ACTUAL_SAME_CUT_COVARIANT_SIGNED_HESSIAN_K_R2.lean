import TOD6_OTHER_END_ACTUAL_SAME_IMMERSION_SIGNED_SCALAR_HESSIAN_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Covariant scalar Gauss: on two tangent directions in the genuine
totally geodesic sheet, the cut Hessian is exactly the normal
derivative of that same defining function times the original K. -/
theorem other_end_actual_same_cut_covariant_signed_hessian_reads_K
    (j : E → X) (f : X → ℝ) (x w u γ : E) (Γ n : X) (K : ℝ)
    (hj : ContDiffAt ℝ (1+1) j x) (hf : ContDiffAt ℝ (1+1) f (j x))
    (hGauss : fderiv ℝ (fderiv ℝ j) x w u + Γ =
      fderiv ℝ j x γ + K • n)
    (hTG : fderiv ℝ (fderiv ℝ f) (j x) (fderiv ℝ j x w) (fderiv ℝ j x u) =
      fderiv ℝ f (j x) Γ) :
    fderiv ℝ (fderiv ℝ (f ∘ j)) x w u - fderiv ℝ (f ∘ j) x γ =
      K * fderiv ℝ f (j x) n := by
  have hChain :=
    ((hf.differentiableAt (by decide)).hasFDerivAt.comp x (hj.differentiableAt (by decide)).hasFDerivAt).fderiv
  rw [other_end_actual_scalar_hessian_on_same_marked_immersion j f x w u hj hf,hChain,
    ContinuousLinearMap.comp_apply,hTG]
  have h := congrArg (fderiv ℝ f (j x)) hGauss
  simp only [map_add,map_smul,smul_eq_mul] at h
  linarith only [h]

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_cut_covariant_signed_hessian_reads_K