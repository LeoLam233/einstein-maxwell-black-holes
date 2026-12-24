import TOD6_OTHER_END_ACTUAL_WRITTEN_SCALE_ABS_AMBIENT_NORMAL
import TOD6_OTHER_END_ACTUAL_SAME_RAISED_CONORMAL_C1_R5
open Set Filter Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification
noncomputable section

/-- With the true unit normalization, the written pressure is exactly
the physical pairing for any test field. The same positive coefficient
converts the physical fixed-axis cap to the literal inward derivative. -/
theorem other_end_actual_exact_positive_cut_row_reads_pressure_and_axis
    (h : Matrix Ix3 Ix3 ℝ) (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (U : SpaceModel → SpaceModel) (x v e : SpaceModel)
    (c a : ℝ) (hC : 0 < c) (ha : 0 < a) (hDet : IsUnit h.det)
    (hI : I x = h⁻¹) (hUnit : endMatrixPair h v v = 1)
    (hD : ∀ w, fderiv ℝ f x w = c * endMatrixPair h w v)
    (hAxis : a ≤ endMatrixPair h e v) :
    otherEndWrittenConormalLength I f x = c ∧
      otherEndWrittenInwardPairing I f U x = endMatrixPair h (U x) v ∧
      0 < fderiv ℝ f x e := by
  have hLength := other_end_actual_written_scale_is_absolute_same_ambient_normal
    h I f x v c c hDet hI hUnit hD rfl
  rw [abs_of_pos hC] at hLength
  refine ⟨hLength, ?_,?_⟩
  · simp only [otherEndWrittenInwardPairing]
    rw [←other_end_actual_conormal_length_same_three_slots,hLength,hD,
      mul_comm, mul_div_cancel_right₀ _ hC.ne']
  · rw [hD]
    exact mul_pos hC (ha.trans_le hAxis)

end
end EMClassification
#print axioms EMClassification.other_end_actual_exact_positive_cut_row_reads_pressure_and_axis
