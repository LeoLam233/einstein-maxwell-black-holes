import TOD6_OTHER_END_ACTUAL_CORNER_NORMALS_JOINT_LIMIT_NONZERO_GAP
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
open Set Filter Function
open scoped Topology RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- A nonzero limiting translation annihilating two distinct
future normalized limiting null rays is strictly spacelike in
the same asymptotic frame. No frame-alignment estimates are needed
for this last exclusion. -/
theorem other_end_actual_translation_orthogonal_to_two_distinct_unit_directions_is_spacelike
    (N : ℝ) (Y a b : SpaceModel) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hne : a ≠ b) (hY : N ≠ 0 ∨ Y ≠ 0)
    (hA : inner ℝ Y a = N) (hB : inner ℝ Y b = N) :
    |N| < ‖Y‖ := by
  have hCalc (w : SpaceModel) (hw : ‖w‖ = 1) (h : inner ℝ Y w = N) :
      ‖Y-N • w‖^2 = ‖Y‖^2-N^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq,hw]; norm_num
    have hwY : inner ℝ w Y = N := (real_inner_comm Y w).trans h
    have hYY : inner ℝ Y Y = ‖Y‖^2 := real_inner_self_eq_norm_sq Y
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hYY,hwY,h,hww]
    ring
  by_contra! h
  have hSq : ‖Y‖^2 ≤ N^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg Y) h 2
    rwa [sq_abs] at hh
  have hZero (w : SpaceModel) (hw : ‖w‖ = 1) (h : inner ℝ Y w = N) : Y = N • w := by
    have h₀ := hCalc w hw h
    have hq : ‖Y-N • w‖^2 = 0 := le_antisymm (h₀.trans_le (sub_nonpos.mpr hSq)) (sq_nonneg _)
    have hq'' : ‖Y-N • w‖ * ‖Y-N • w‖ = 0 := by simpa only [pow_two] using hq
    have hq' : ‖Y-N • w‖ = 0 := (mul_eq_zero.mp hq'').elim id id
    exact sub_eq_zero.mp (norm_eq_zero.mp hq')
  have h₁ := hZero a ha hA
  have h₂ := hZero b hb hB
  by_cases hd₀ : N = 0
  · have hY₀ : Y = 0 := by simpa only [hd₀,zero_smul] using h₁
    exact hY.elim (fun h => h hd₀) (fun h => h hY₀)
  · apply hne
    have he := congrArg (fun w : SpaceModel => N⁻¹ • w) (h₁.symm.trans h₂)
    simpa only [inv_smul_smul₀ hd₀] using he

end
end EMClassification
#print axioms EMClassification.other_end_actual_translation_orthogonal_to_two_distinct_unit_directions_is_spacelike


