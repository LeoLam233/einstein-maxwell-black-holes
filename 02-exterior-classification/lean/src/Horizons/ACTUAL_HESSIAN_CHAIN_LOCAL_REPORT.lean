import TOD6_HORIZON_ACTUAL_FULL_HESSIAN_COMP_CHAIN_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Actual common-neighborhood first-order chain receipts used when
transporting the original Christoffel graph equation. -/
theorem horizon_actual_hessian_chain_receipt_from_local_differentiability
    (a : F → G) (b : E → F) (x : E)
    (hb : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ b y)
    (ha : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ a (b y)) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ (a ∘ b) y =
      (fderiv ℝ a (b y)).comp (fderiv ℝ b y) := by
  filter_upwards [hb,ha] with y hy hy'
  exact (hy'.hasFDerivAt.comp y hy.hasFDerivAt).fderiv

end
end EMClassification
#print axioms EMClassification.horizon_actual_hessian_chain_receipt_from_local_differentiability
