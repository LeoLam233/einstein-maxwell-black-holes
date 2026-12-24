import TOD6_ACTUAL_STATIONARY_EXP

open Set Function
namespace EMClassification
noncomputable section
variable {E F X : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup X] [Module ℝ X]

/-- The projection of an immersed null graph along a timelike
vertical has injective derivative. It suffices that every tangent
has nonnegative squared length; this applies directly to the
positive screen block and the null longitudinal row. -/
theorem horizon_upper_support_projection_injective
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (L : X →ₗ[ℝ] E) (P : E →ₗ[ℝ] F) (t : E)
    (hL : Injective L) (ht : B t t < 0)
    (hker : ∀ e, P e = 0 → ∃ a : ℝ, e = a • t)
    (hPos : ∀ x, 0 ≤ B (L x) (L x)) :
    Injective (P.comp L) := by
  intro x y hxy
  have h0 : P (L (x-y)) = 0 := by
    change P (L x) = P (L y) at hxy
    rw [map_sub,map_sub,hxy,sub_self]
  obtain ⟨a,ha⟩ := hker _ h0
  have hP := hPos (x-y)
  rw [ha] at hP
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hP
  have haz : a = 0 := by
    by_contra hne
    have hNeg := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) ht
    nlinarith only [hP,hNeg]
  have hL0 : L (x-y) = L 0 := by rw [ha,haz,zero_smul,map_zero]
  exact sub_eq_zero.mp (hL hL0)

end
end EMClassification
#print axioms EMClassification.horizon_upper_support_projection_injective

