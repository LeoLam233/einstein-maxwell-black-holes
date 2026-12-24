import TOD6_OTHER_END_ACTUAL_RAISE_TWO_ARBITRARY_NORMAL_SCREEN_BLOCKS_R3
import TOD4_LEVI_TABLE_R3

open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section
set_option maxHeartbeats 1300000

private theorem eps_mixed_first_pair_forces_mixed_last_pair
    (i j k l : Ix4)
    (hij : (otherEndNormalScreenIndex i ↔ otherEndNormalScreenIndex j) = False)
    (hkl : otherEndNormalScreenIndex k ↔ otherEndNormalScreenIndex l) :
    leviCivita i j k l = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | (simp [otherEndNormalScreenIndex] at hij; done)
    | (simp [otherEndNormalScreenIndex] at hkl; done)
    | apply LeviTable.eps_eq01
    | apply LeviTable.eps_eq02
    | apply LeviTable.eps_eq03
    | apply LeviTable.eps_eq12
    | apply LeviTable.eps_eq13
    | apply LeviTable.eps_eq23

/-- The actual Hodge dual preserves the original normal/screen blocks
in a block-orthogonal basis, independently of the metric inside either
block and independently of the orientation sign. -/
theorem other_end_actual_point_dual_preserves_arbitrary_normal_screen_blocks
    (g F : FourMatrix) (s : ℝ) (hg : IsUnit g.det)
    (hG : otherEndNormalScreenBlocks g) (hF : otherEndNormalScreenBlocks F) :
    otherEndNormalScreenBlocks (physicalPointDual g F s) := by
  intro i j hij
  let W := (g⁻¹*F)*(g⁻¹).transpose
  have hW : otherEndNormalScreenBlocks W :=
    other_end_actual_raise_two_preserves_normal_screen_blocks g F hg hG hF
  change (_ / 2) * (∑ k : Ix4, ∑ l : Ix4, leviCivita i j k l * W k l) = 0
  suffices h : (∑ k : Ix4, ∑ l : Ix4, leviCivita i j k l * W k l) = 0 by rw [h,mul_zero]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  by_cases hkl : otherEndNormalScreenIndex k ↔ otherEndNormalScreenIndex l
  · rw [eps_mixed_first_pair_forces_mixed_last_pair i j k l hij hkl,zero_mul]
  · rw [hW k l (propext (iff_false_intro hkl)),mul_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_point_dual_preserves_arbitrary_normal_screen_blocks