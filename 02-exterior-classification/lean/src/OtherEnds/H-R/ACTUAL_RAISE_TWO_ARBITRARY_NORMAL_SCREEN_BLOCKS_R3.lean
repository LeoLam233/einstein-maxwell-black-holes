import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
open scoped Matrix
namespace EMClassification.Tod4
noncomputable section

def otherEndNormalScreenIndex (i : Ix4) : Prop := i.val < 2

def otherEndNormalScreenBlocks (F : FourMatrix) : Prop :=
  ∀ i j, (otherEndNormalScreenIndex i ↔ otherEndNormalScreenIndex j) = False → F i j = 0

private def splitSign (i : Ix4) : ℝ := if i.val < 2 then 1 else -1
private def splitDiag : FourMatrix := Matrix.diagonal splitSign

private theorem splitBlocks_iff_commutes (F : FourMatrix) :
    otherEndNormalScreenBlocks F ↔ splitDiag * F = F * splitDiag := by
  constructor
  · intro h
    ext i j
    simp only [splitDiag,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · simp [splitSign,hi,hj]
    · have h0 : F i j = 0 := h i j (propext (by simp [otherEndNormalScreenIndex,hi,hj]))
      simp [h0]
    · have h0 : F i j = 0 := h i j (propext (by simp [otherEndNormalScreenIndex,hi,hj]))
      simp [h0]
    · simp [splitSign,hi,hj]
  · intro h i j hn
    have hh := congrArg (fun M : FourMatrix => M i j) h
    simp only [splitDiag,Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · simp [otherEndNormalScreenIndex,hi,hj] at hn
    · simp [splitSign,hi,hj] at hh
      linarith
    · simp [splitSign,hi,hj] at hh
      linarith
    · simp [otherEndNormalScreenIndex,hi,hj] at hn

private theorem split_commutes_inverse (g : FourMatrix) (hg : IsUnit g.det)
    (h : splitDiag * g = g * splitDiag) :
    splitDiag * g⁻¹ = g⁻¹ * splitDiag := by
  calc
    splitDiag * g⁻¹ = (g⁻¹*g) * (splitDiag * g⁻¹) := by rw [Matrix.nonsing_inv_mul g hg,Matrix.one_mul]
    _ = g⁻¹ * ((g * splitDiag) * g⁻¹) := by simp only [Matrix.mul_assoc]
    _ = g⁻¹ * (splitDiag * (g * g⁻¹)) := by rw [←h,Matrix.mul_assoc]
    _ = g⁻¹ * splitDiag := by rw [Matrix.mul_nonsing_inv g hg,Matrix.mul_one]

/-- Raising both indices of a block form in the *same* physical
normal/screen decomposition preserves blocks, with no orthonormality
assumption on either basis. -/
theorem other_end_actual_raise_two_preserves_normal_screen_blocks
    (g F : FourMatrix) (hg : IsUnit g.det)
    (hG : otherEndNormalScreenBlocks g) (hF : otherEndNormalScreenBlocks F) :
    otherEndNormalScreenBlocks ((g⁻¹*F)*(g⁻¹).transpose) := by
  have hgi := split_commutes_inverse g hg ((splitBlocks_iff_commutes g).mp hG)
  have hFi := (splitBlocks_iff_commutes F).mp hF
  have hgt : splitDiag * (g⁻¹).transpose = (g⁻¹).transpose * splitDiag := by
    have h := congrArg Matrix.transpose hgi.symm
    have hs : splitDiag.transpose = splitDiag := by
      ext i j
      by_cases hij : i=j
      · subst j; rfl
      · have hji : j ≠ i := fun h => hij h.symm
        simp [splitDiag,Matrix.transpose_apply,Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ hji]
    simpa only [Matrix.transpose_mul,hs] using h
  apply (splitBlocks_iff_commutes _).mpr
  calc
    splitDiag * (g⁻¹*F*(g⁻¹).transpose) =
        ((splitDiag*g⁻¹)*F)*(g⁻¹).transpose := by simp only [Matrix.mul_assoc]
    _ = g⁻¹ * ((F*splitDiag)*(g⁻¹).transpose) := by rw [hgi]; simp only [Matrix.mul_assoc,←hFi]
    _ = (g⁻¹*F*(g⁻¹).transpose)*splitDiag := by simp only [Matrix.mul_assoc,hgt]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_raise_two_preserves_normal_screen_blocks