import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_CHART_LOWER_TRANSFER_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Transfer a lower tube estimate using the exact transition germ
at the physical tube point, so that no quantitative global chart
equivalence is being assumed. -/
theorem horizon_tube_lower_differential_from_inverse_chart_germ
    {Q E F : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Y : Q → E) (Z : Q → F) (back : F → E) (q : Q)
    (hZ : DifferentiableAt ℝ Z q) (hBack : DifferentiableAt ℝ back (Z q))
    (hSame : Y =ᶠ[𝓝 q] (back ∘ Z))
    (c C : ℝ) (hC : 0 < C) (hLower : ∀ v, c*‖v‖ ≤ ‖fderiv ℝ Y q v‖)
    (hB : ‖fderiv ℝ back (Z q)‖ ≤ C) :
    ∀ v, (c/C)*‖v‖ ≤ ‖fderiv ℝ Z q v‖ := by
  have h := hBack.hasFDerivAt.comp q hZ.hasFDerivAt
  have h' := h.congr_of_eventuallyEq hSame
  exact horizon_tube_lower_differential_inverse_transition _ _ _ c C hC hLower hB h'.fderiv.symm

end
end EMClassification
#print axioms EMClassification.horizon_tube_lower_differential_from_inverse_chart_germ