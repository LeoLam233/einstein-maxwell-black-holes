import NULL_AREA_AFFINE_ABS_REGULARITY_R2

open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace EMClassification

/-- Closed interval absolute continuity of the test trace follows
from local C¹ germs on the actual closed ray. No global extension
through an infinite affine endpoint is needed. -/
theorem nullArea_trace_AC_from_local {φ : ℝ → ℝ} (r : ℝ)
    (h : ∀ x ∈ uIcc 0 r, ∃ F : ℝ → ℝ, ContDiffAt ℝ 1 F x ∧
      φ =ᶠ[𝓝[uIcc 0 r] x] F) : AbsolutelyContinuousOnInterval φ 0 r := by
  have hlip : LocallyLipschitzOn (uIcc 0 r) φ := by
    intro x hx
    obtain ⟨F,hF,hEq⟩ := h x hx
    obtain ⟨K,U,hU,hLip⟩ := hF.exists_lipschitzOnWith
    let T : Set ℝ := {t | φ t = F t} ∩ U
    have hT : T ∈ 𝓝[uIcc 0 r] x := inter_mem hEq (nhdsWithin_le_nhds hU)
    refine ⟨K,T,hT,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [ha.1,hb.1]
    exact hLip.dist_le_mul a ha.2 b hb.2
  obtain ⟨K,hK⟩ := hlip.exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

end EMClassification
#print axioms EMClassification.nullArea_trace_AC_from_local
