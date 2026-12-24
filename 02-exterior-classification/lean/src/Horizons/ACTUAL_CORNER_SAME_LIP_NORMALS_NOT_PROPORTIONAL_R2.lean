import Mathlib.Analysis.Normed.Operator.Basic
import TOD2_WEDGE_TWO_NULL_SCREEN_POSITIVE_EXACT_R2
import Mathlib.Tactic.Linarith

open Set Filter Function Metric
namespace EMClassification
noncomputable section

/-- The two normalized physical conormals on the original lip
are not multiples if their true vertical-gap derivative is
strict. The common time-column fixes the otherwise free scale. -/
theorem horizon_corner_same_lip_normal_covectors_not_proportional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : E →L[ℝ] ℝ) (time axis : E) (hP : P time = 1) (hQ : Q time = 1)
    (hGap : P axis < Q axis) :
    ∀ r : ℝ, Q ≠ r • P := by
  intro r h
  have ht := congrArg (fun F : E →L[ℝ] ℝ => F time) h
  simp only [hP,hQ,smul_apply,smul_eq_mul,mul_one] at ht
  have hEq : Q = P := by rw [h,←ht,one_smul]
  exact (lt_irrefl _ (hEq ▸ hGap))

theorem horizon_corner_same_lip_raised_normals_not_proportional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : (E →L[ℝ] ℝ) →L[ℝ] E) (hR : Injective R)
    (P Q : E →L[ℝ] ℝ) (time axis : E) (hP : P time = 1) (hQ : Q time = 1)
    (hGap : P axis < Q axis) :
    ∀ r : ℝ, R Q ≠ r • R P := by
  intro r h
  apply horizon_corner_same_lip_normal_covectors_not_proportional P Q time axis hP hQ hGap r
  apply hR
  rwa [map_smul]

end
end EMClassification
#print axioms EMClassification.horizon_corner_same_lip_normal_covectors_not_proportional
#print axioms EMClassification.horizon_corner_same_lip_raised_normals_not_proportional
