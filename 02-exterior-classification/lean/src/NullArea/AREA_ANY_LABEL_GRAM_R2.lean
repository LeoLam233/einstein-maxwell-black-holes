import RAY_ACTUAL_WRITTEN_START_AREA_POS_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

/-- Strict two-dimensional Gram density for any pair with no scalar
dependence, proved on the same positive bilinear pullback. -/
theorem rayGramDet_positive_of_residual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x ≠ 0, 0 < B x x) {v w : E} (hv : v ≠ 0)
    (hw : ∀ c : ℝ, w - c • v ≠ 0) :
    0 < rayGramDet (B v v) (B v w) (B w w) := by
  have h₀ := hp v hv
  let c := B v w / B v v
  have h₁ := hp (w-c • v) (hw c)
  have hq : B v v * (B (w-c • v) (w-c • v)) =
      rayGramDet (B v v) (B v w) (B w w) := by
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hs w v,c,rayGramDet]
    field_simp [h₀.ne']
    ring
  rw [← hq]
  exact mul_pos h₀ h₁

end EMClassification
#print axioms EMClassification.rayGramDet_positive_of_residual
