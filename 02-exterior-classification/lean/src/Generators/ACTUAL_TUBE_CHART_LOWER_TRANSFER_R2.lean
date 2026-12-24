import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_LIFT_COFINAL_FROM_PHYSICAL_INVERSE_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A quantitative lower bound in one physical chart transfers to a
second chart using only the upper bound for the inverse transition.
In particular, arbitrarily bad behavior of that chart away from the
terminal event does not enter the finite lift. -/
theorem horizon_tube_lower_differential_inverse_transition
    {Q E F : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D₁ : Q →L[ℝ] E) (D₂ : Q →L[ℝ] F) (B : F →L[ℝ] E)
    (c C : ℝ) (hC : 0 < C)
    (hL : ∀ v, c*‖v‖ ≤ ‖D₁ v‖)
    (hB : ‖B‖ ≤ C) (hRead : B.comp D₂ = D₁) :
    ∀ v, (c/C)*‖v‖ ≤ ‖D₂ v‖ := by
  intro v
  have he : B (D₂ v) = D₁ v := congrArg (fun A : Q →L[ℝ] E => A v) hRead
  have h := (hL v).trans ((he ▸ B.le_opNorm (D₂ v)).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
  calc
    (c/C)*‖v‖ = (c*‖v‖)/C := by ring
    _ ≤ ‖D₂ v‖ := (div_le_iff₀ hC).2 (by simpa only [mul_comm C ‖D₂ v‖] using h)

end
end EMClassification
#print axioms EMClassification.horizon_tube_lower_differential_inverse_transition