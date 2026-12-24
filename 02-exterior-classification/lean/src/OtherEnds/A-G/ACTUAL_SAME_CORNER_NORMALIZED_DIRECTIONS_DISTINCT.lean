import TOD6_HORIZON_ACTUAL_CORNER_SAME_LIP_NORMALS_NOT_PROPORTIONAL_R2
import Mathlib.Tactic.Linarith

namespace EMClassification
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup X] [Module ℝ X]

/-- The two signed conormals of one original corner cannot give the
same spatial velocity after normalizing in a common cut. The written
time column, not a separately picked frame, fixes the scale. -/
theorem other_end_actual_same_corner_spatial_directions_are_distinct
    (B : E →L[ℝ] E →L[ℝ] ℝ) (n : E) (J : X →ₗ[ℝ] E)
    (qNeg qPos : E →L[ℝ] ℝ) (W e k l : E)
    (hNeg : ∀ z, qNeg z = -B k z) (hPos : ∀ z, qPos z = -B l z)
    (hNegW : qNeg W = 1) (hPosW : qPos W = 1)
    (hGap : qPos e < qNeg e)
    (u v : X) (a b : ℝ)
    (hk : k = a • (n+J u)) (hl : l = b • (n+J v)) :
    u ≠ v := by
  intro h
  subst v
  have h₁ := hNeg W
  have h₂ := hPos W
  rw [hNegW,hk,map_smul,smul_apply,smul_eq_mul] at h₁
  rw [hPosW,hl,map_smul,smul_apply,smul_eq_mul] at h₂
  have hB : B (n+J u) W ≠ 0 := by
    intro he
    rw [he,mul_zero,neg_zero] at h₁
    exact one_ne_zero h₁
  have hab : a = b := mul_right_cancel₀ hB (by linarith only [h₁,h₂])
  have hKL : k = l := by rw [hk,hl,hab]
  exact (ne_of_lt hGap) ((hPos e).trans (by rw [←hKL,←hNeg]))

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_corner_spatial_directions_are_distinct