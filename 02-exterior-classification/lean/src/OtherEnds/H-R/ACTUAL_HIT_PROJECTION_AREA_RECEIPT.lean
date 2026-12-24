import TOD6_OTHER_END_PROJECTED_DENSITY_PRICE_R2
import RAY_ACTUAL_AREA_MONOTONE_COMPLETE_R2
open Set
namespace EMClassification
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem other_end_true_hit_projection_density_le_initial_sphere_density
    (B Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) (hQ : ∀ u v, Q u v = Q v u)
    (hBp : ∀ v ≠ 0, 0 < B v v) (hQp : ∀ v, 0 ≤ Q v v)
    (C G₀ G₁ : ℝ) (hC : 0 ≤ C) (hG₀ : 0 < G₀)
    (hLe : ∀ v, Q v v ≤ C*B v v) (v w : V)
    (hRead : otherEndGram2 B v w = G₁)
    (hRay : Real.sqrt G₁ / Real.sqrt G₀ ≤ 1) :
    Real.sqrt (otherEndGram2 Q v w) ≤ C * Real.sqrt G₀ := by
  have h := other_end_projected_area_density_uniform_actual_price B Q hB hQ hBp hQp C hC hLe v w
  rw [hRead] at h
  have hs : Real.sqrt G₁ ≤ Real.sqrt G₀ := by
    have hm := (div_le_iff₀ (Real.sqrt_pos.2 hG₀)).mp hRay
    simpa only [one_mul] using hm
  exact h.trans (mul_le_mul_of_nonneg_left hs hC)

end
end EMClassification
#print axioms EMClassification.other_end_true_hit_projection_density_le_initial_sphere_density