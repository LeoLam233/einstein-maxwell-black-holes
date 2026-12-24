import TOD6_OTHER_END_ACTUAL_NATIVE_RAISE_TIME_ROW_SPATIAL
open scoped Matrix BigOperators
namespace EMClassification
noncomputable section

/-- Contract the genuinely raised time row against one fixed spatial
direction using the native cut matrix. It pays exactly the lowered
time row in the same physical slots. -/
theorem other_end_actual_native_raised_row_pairing_reads_lowered_row
    (h : Matrix Ix3 Ix3 ℝ) (F : Matrix Ix4 Ix4 ℝ)
    (hh : IsUnit h.det) (hSym : ∀ i j, h i j = h j i)
    (v : Ix3 → ℝ) :
    let W := h⁻¹ *ᵥ (fun i : Ix3 => F 0 i.succ)
    (∑ i : Ix3, ∑ j : Ix3, W i*v j*h i j) = ∑ j : Ix3, v j*F 0 j.succ := by
  intro W
  have hInv : h *ᵥ W = fun j => F 0 j.succ := by
    change h *ᵥ (h⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv h hh,Matrix.one_mulVec]
  calc
    _ = ∑ j : Ix3, v j*(h *ᵥ W) j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hSym i j]
      ring
    _ = _ := by rw [hInv]

/-- Along the true lower/upper null rows, one skew form gives a single
inward pressure, with the relative sign fixed by the chosen quadrant. -/
theorem other_end_actual_native_opposite_null_rows_give_one_inward_pressure
    (h : Matrix Ix3 Ix3 ℝ) (F : Matrix Ix4 Ix4 ℝ) (a : ℝ)
    (hh : IsUnit h.det) (hSym : ∀ i j, h i j = h j i)
    (hF : ∀ i j, F i j = -F j i) (v w : Ix3 → ℝ)
    (hv : ∀ j, ∑ i, Fin.cases (1:ℝ) v i*F i j =
      a*(∑ i, Fin.cases (1:ℝ) v i*otherEndNormalCutBlock h i j))
    (hw : ∀ j, ∑ i, Fin.cases (1:ℝ) w i*F i j =
      (-a)*(∑ i, Fin.cases (1:ℝ) w i*otherEndNormalCutBlock h i j)) :
    let W := h⁻¹ *ᵥ (fun i : Ix3 => F 0 i.succ)
    (∑ i : Ix3, ∑ j : Ix3, W i*(-v j)*h i j) = -a ∧
    (∑ i : Ix3, ∑ j : Ix3, W i*w j*h i j) = -a := by
  intro W
  have h0 : F 0 0 = 0 := by linarith only [hF 0 0]
  have row (u : Ix3 → ℝ) (c : ℝ)
      (hR : ∀ j, ∑ i, Fin.cases (1:ℝ) u i*F i j =
        c*(∑ i, Fin.cases (1:ℝ) u i*otherEndNormalCutBlock h i j)) :
      (∑ j : Ix3, u j*F 0 j.succ) = c := by
    have q := hR 0
    have hL : (∑ i, Fin.cases (1:ℝ) u i*F i 0) = ∑ j : Ix3, u j*F j.succ 0 := by
      rw [Fin.sum_univ_succ]
      simp [h0]
    have hR' : (∑ i, Fin.cases (1:ℝ) u i*otherEndNormalCutBlock h i 0) = -1 := by
      rw [Fin.sum_univ_succ]
      simp [otherEndNormalCutBlock]
    rw [hL,hR'] at q
    have h : (∑ j : Ix3, u j*F j.succ 0) = -(∑ j : Ix3, u j*F 0 j.succ) := by
      simp_rw [hF _ 0,mul_neg,Finset.sum_neg_distrib]
    rw [h] at q
    linarith only [q]
  constructor
  · change (∑ i : Ix3, ∑ j : Ix3, W i*(fun j : Ix3 => -v j) j*h i j) = -a
    rw [other_end_actual_native_raised_row_pairing_reads_lowered_row h F hh hSym]
    simpa only [neg_mul,Finset.sum_neg_distrib] using congrArg Neg.neg (row v a hv)
  · rw [other_end_actual_native_raised_row_pairing_reads_lowered_row h F hh hSym]
    exact row w (-a) hw

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_raised_row_pairing_reads_lowered_row
#print axioms EMClassification.other_end_actual_native_opposite_null_rows_give_one_inward_pressure