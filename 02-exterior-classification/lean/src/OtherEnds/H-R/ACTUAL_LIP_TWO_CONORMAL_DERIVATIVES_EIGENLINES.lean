import TOD6_OTHER_END_ACTUAL_SCREEN_PRESERVING_SKEW_TWO_NULL_LINES_R3
namespace EMClassification
noncomputable section
variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]

/-- Convert the two actual conormal derivatives in an immersed lip
into normal null eigenlines. The range condition concerns the same
two physical conormal kernels; no auxiliary screen is chosen. -/
theorem other_end_actual_lip_two_conormal_derivatives_produce_null_eigenlines
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hG : ∀ u v, g u v = g v u)
    (A : V →ₗ[ℝ] V) (hA : ∀ u v, g (A u) v = -g u (A v))
    (k l : V) (hk : g k k = 0) (hl : g l l = 0) (hkl : g k l ≠ 0)
    (hPos : ∀ w ≠ 0, g k w = 0 → g l w = 0 → 0 < g w w)
    (J : E →ₗ[ℝ] V)
    (hRange : ∀ w, g k w = 0 → g l w = 0 → ∃ a, J a = w)
    (hDerivativeK : ∀ a, g k (A (J a)) = 0)
    (hDerivativeL : ∀ a, g l (A (J a)) = 0) :
    ∃ μ : ℝ, A k = μ • k ∧ A l = (-μ) • l := by
  apply other_end_actual_screen_preserving_skew_has_opposite_null_eigenvalues g hG A hA k l hk hl hkl hPos
  intro w hwk hwl
  obtain ⟨a,rfl⟩ := hRange w hwk hwl
  exact ⟨hDerivativeK a,hDerivativeL a⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_lip_two_conormal_derivatives_produce_null_eigenlines