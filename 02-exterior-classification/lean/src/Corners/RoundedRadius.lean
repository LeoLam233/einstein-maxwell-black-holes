import C30RSeat03NativeBarrierEvent
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The transition is supported strictly between half scale and full scale,
so it agrees on an OPEN band with the rounded, identically static metric. -/
def c30rRealHalfRatioCut (r:ℝ):ℝ:=Real.smoothTransition (4*r-5/2)
def c30rRealRoundingRatio (r:ℝ):ℝ:=Real.smoothTransition (8*r-5/2)
def c30rRealRoundedRadius (r:ℝ):ℝ:=(1-c30rRealRoundingRatio r)/3+c30rRealRoundingRatio r*r

theorem c30r_the_two_fixed_smooth_physical_scales_give_one_literal_transition_with_a_positive_rounded_radius :
    ContDiff ℝ ∞ c30rRealHalfRatioCut ∧ (∀r,c30rRealHalfRatioCut r∈Icc (0:ℝ) 1) ∧
    (∀r:ℝ,r≤5/8→c30rRealHalfRatioCut r=0) ∧ (∀r:ℝ,7/8≤r→c30rRealHalfRatioCut r=1) ∧
    ContDiff ℝ ∞ c30rRealRoundedRadius ∧ (∀r,0<c30rRealRoundedRadius r) ∧
    (∀r:ℝ,r≤5/16→c30rRealRoundedRadius r=1/3) ∧ (∀r:ℝ,7/16≤r→c30rRealRoundedRadius r=r):=by
  have cs:ContDiff ℝ ∞ Real.smoothTransition:=Real.smoothTransition.contDiff
  have ch:ContDiff ℝ ∞ c30rRealHalfRatioCut:=cs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have cr:ContDiff ℝ ∞ c30rRealRoundingRatio:=cs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have band(r:ℝ):Real.smoothTransition r∈Icc (0:ℝ) 1:=⟨Real.smoothTransition.nonneg r,Real.smoothTransition.le_one r⟩
  have rounded:ContDiff ℝ ∞ c30rRealRoundedRadius:=((contDiff_const.sub cr).div_const 3).add (cr.mul contDiff_id)
  have small(r:ℝ)(hr:r≤5/16):c30rRealRoundingRatio r=0:=Real.smoothTransition.zero_of_nonpos (by linarith)
  have big(r:ℝ)(hr:7/16≤r):c30rRealRoundingRatio r=1:=Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨ch,fun r=>band _,fun r h=>Real.smoothTransition.zero_of_nonpos (by linarith),fun r h=>Real.smoothTransition.one_of_one_le (by linarith),rounded,?_,?_,?_⟩
  · intro r
    by_cases h:r≤5/16
    · rw [c30rRealRoundedRadius,small r h];norm_num
    · have rp:0<r:=(by norm_num:(0:ℝ)<5/16).trans (lt_of_not_ge h)
      have b:c30rRealRoundingRatio r∈Icc (0:ℝ) 1:=band _
      unfold c30rRealRoundedRadius
      rcases eq_or_lt_of_le b.1 with eq|pos
      · rw [←eq];norm_num
      · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr b.2) (by norm_num)) (mul_pos pos rp)
  · intro r hr;rw [c30rRealRoundedRadius,small r hr];ring
  · intro r hr;rw [c30rRealRoundedRadius,big r hr];ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_the_two_fixed_smooth_physical_scales_give_one_literal_transition_with_a_positive_rounded_radius
