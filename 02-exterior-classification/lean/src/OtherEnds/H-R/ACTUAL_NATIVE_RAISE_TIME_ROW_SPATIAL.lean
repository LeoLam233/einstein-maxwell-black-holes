import TOD6_OTHER_END_ACTUAL_NATIVE_KID_FRAME_INVERSE_BLOCK_R4
open scoped Matrix BigOperators
namespace EMClassification
noncomputable section

/-- The time row of a true skew form, raised in the same native
normal-plus-cut metric, gives a spatial field with no time component.
The spatial vector is obtained by the same actual inverse cut matrix. -/
theorem other_end_actual_native_raise_time_row_has_only_spatial_slots
    (h : Matrix Ix3 Ix3 ℝ) (hh : IsUnit h.det)
    (F : Matrix Ix4 Ix4 ℝ) (hF : F 0 0 = 0) :
    (otherEndNormalCutBlock h)⁻¹ *ᵥ F 0 =
      Fin.cases 0 ((h⁻¹) *ᵥ (fun i : Ix3 => F 0 i.succ)) := by
  rw [other_end_normal_cut_block_inverse_reads_same_spatial_inverse h hh]
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [otherEndNormalCutBlock,hF]
  · simp [otherEndNormalCutBlock,Matrix.mulVec,dotProduct]

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_raise_time_row_has_only_spatial_slots