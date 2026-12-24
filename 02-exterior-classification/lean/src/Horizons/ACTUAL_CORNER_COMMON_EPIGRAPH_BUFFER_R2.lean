import Mathlib.Tactic

namespace EMClassification

theorem horizon_corner_one_common_epigraph_buffer
    (top C : ℝ) (hTop : 0 < top) (hC : 0 ≤ C) :
    ∃ ρ > (0:ℝ), ∃ r > (0:ℝ), r+2*C*ρ < top := by
  have hD : 0 < 1+C := by linarith only [hC]
  refine ⟨top/(8*(1+C)),div_pos hTop (mul_pos (by norm_num) hD),top/4,by positivity,?_⟩
  have hfrac : C/(1+C) ≤ 1 := (div_le_one hD).2 (by linarith)
  have hEq : 2*C*(top/(8*(1+C))) = (top/4)*(C/(1+C)) := by
    field_simp [ne_of_gt hD]
    ring
  rw [hEq]
  have hbd := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ top/4 by positivity)
  linarith only [hbd,hTop]

end EMClassification
#print axioms EMClassification.horizon_corner_one_common_epigraph_buffer
