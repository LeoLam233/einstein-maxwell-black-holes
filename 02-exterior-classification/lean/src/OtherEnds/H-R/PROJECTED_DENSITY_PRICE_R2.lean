import TOD6_OTHER_END_PROJECTED_GRAM_PRICE_R2
open Set
namespace EMClassification
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem other_end_projected_area_density_uniform_actual_price
    (B Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) (hQ : ∀ u v, Q u v = Q v u)
    (hBp : ∀ v ≠ 0, 0 < B v v) (hQp : ∀ v, 0 ≤ Q v v)
    (C : ℝ) (hC : 0 ≤ C) (hLe : ∀ v, Q v v ≤ C*B v v) (v w : V) :
    Real.sqrt (otherEndGram2 Q v w) ≤ C*Real.sqrt (otherEndGram2 B v w) := by
  have h := Real.sqrt_le_sqrt (other_end_projected_gram_jacobian_uniform_price
    B Q hB hQ hBp hQp C hC hLe v w)
  rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq_eq_abs,abs_of_nonneg hC] at h
  exact h

end
end EMClassification
#print axioms EMClassification.other_end_projected_area_density_uniform_actual_price