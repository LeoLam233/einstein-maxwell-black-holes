import TOD6_OTHER_END_ACTUAL_HODGE_ARBITRARY_NORMAL_SCREEN_BLOCKS_R3

open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

private theorem sameNormalEps_reverse (k l : Ix4) :
    leviCivita 1 0 k l = -leviCivita 0 1 k l := by
  let u : Ix4 → Ix4 := ![0,1,k,l]
  let q : Equiv.Perm Ix4 := Equiv.swap 0 1
  have h := leviSlots_reindex u q
  have h0 : q 0 = 1 := Equiv.swap_apply_left _ _
  have h1 : q 1 = 0 := Equiv.swap_apply_right _ _
  have h2 : q 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h3 : q 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hq : q.sign = -1 := Equiv.Perm.sign_swap (by decide : (0:Ix4) ≠ 1)
  unfold leviSlots at h
  simp only [h0,h1,h2,h3,hq] at h
  simpa [u] using h

private theorem sameNormalDual_rows (G F : FourMatrix) (s : ℝ) :
    physicalPointDual G F s 0 0 = 0 ∧ physicalPointDual G F s 1 1 = 0 ∧
    physicalPointDual G F s 1 0 = -physicalPointDual G F s 0 1 := by
  unfold physicalPointDual signedHodgeMatrix
  constructor
  · simp [LeviTable.eps_eq01]
  constructor
  · simp [LeviTable.eps_eq01]
  · simp only [sameNormalEps_reverse,neg_mul,Finset.sum_neg_distrib,mul_neg]

/-- In actual basis (first two columns the two physical nulls), any
form with zero mixed block has exact opposite normalized null rows.
Only the null-plane Gram slots are used. -/
theorem other_end_actual_same_split_form_two_null_rows
    (G F : FourMatrix) (hG : otherEndNormalScreenBlocks G) (hF : otherEndNormalScreenBlocks F)
    (h00 : G 0 0 = 0) (h11 : G 1 1 = 0) (h01 : G 0 1 ≠ 0) (h10 : G 1 0 = G 0 1)
    (hF00 : F 0 0 = 0) (hF11 : F 1 1 = 0) (hF10 : F 1 0 = -F 0 1) :
    ∃ c : ℝ, (∀ j, F 0 j = c * G 0 j) ∧ (∀ j, F 1 j = (-c) * G 1 j) := by
  let c := F 0 1 / G 0 1
  have hc : c * G 0 1 = F 0 1 := div_mul_cancel₀ _ h01
  have clear0 (j : Ix4) (hj : 2 ≤ j.val) : F 0 j = 0 ∧ G 0 j = 0 := by
    have h : (otherEndNormalScreenIndex 0 ↔ otherEndNormalScreenIndex j) = False :=
      propext (by simp [otherEndNormalScreenIndex,not_lt.mpr hj])
    exact ⟨hF 0 j h,hG 0 j h⟩
  have clear1 (j : Ix4) (hj : 2 ≤ j.val) : F 1 j = 0 ∧ G 1 j = 0 := by
    have h : (otherEndNormalScreenIndex 1 ↔ otherEndNormalScreenIndex j) = False :=
      propext (by simp [otherEndNormalScreenIndex,not_lt.mpr hj])
    exact ⟨hF 1 j h,hG 1 j h⟩
  refine ⟨c,?_,?_⟩
  · intro j
    fin_cases j
    · simp [hF00,h00]
    · exact hc.symm
    · change F 0 2 = c * G 0 2; obtain ⟨ha,hb⟩ := clear0 2 (by decide); rw [ha,hb,mul_zero]
    · change F 0 3 = c * G 0 3; obtain ⟨ha,hb⟩ := clear0 3 (by decide); rw [ha,hb,mul_zero]
  · intro j
    fin_cases j
    · change F 1 0 = (-c) * G 1 0; rw [hF10,h10,neg_mul,hc]
    · simp [hF11,h11]
    · change F 1 2 = (-c) * G 1 2; obtain ⟨ha,hb⟩ := clear1 2 (by decide); rw [ha,hb,mul_zero]
    · change F 1 3 = (-c) * G 1 3; obtain ⟨ha,hb⟩ := clear1 3 (by decide); rw [ha,hb,mul_zero]

theorem other_end_actual_original_hodge_same_split_two_null_rows
    (G F : FourMatrix) (s : ℝ) (hDet : IsUnit G.det)
    (hG : otherEndNormalScreenBlocks G) (hF : otherEndNormalScreenBlocks F)
    (h00 : G 0 0 = 0) (h11 : G 1 1 = 0) (h01 : G 0 1 ≠ 0) (h10 : G 1 0 = G 0 1) :
    let D := physicalPointDual G F s
    ∃ c : ℝ, (∀ j, D 0 j = c * G 0 j) ∧ (∀ j, D 1 j = (-c) * G 1 j) := by
  intro D
  obtain ⟨hd0,hd1,hd10⟩ := sameNormalDual_rows G F s
  exact other_end_actual_same_split_form_two_null_rows G D hG
    (other_end_actual_point_dual_preserves_arbitrary_normal_screen_blocks G F s hDet hG hF)
    h00 h11 h01 h10 hd0 hd1 hd10

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_same_split_form_two_null_rows
#print axioms EMClassification.Tod4.other_end_actual_original_hodge_same_split_two_null_rows