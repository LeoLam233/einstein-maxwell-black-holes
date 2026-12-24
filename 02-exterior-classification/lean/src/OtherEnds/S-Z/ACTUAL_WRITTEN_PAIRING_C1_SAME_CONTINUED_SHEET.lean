import TOD6_OTHER_END_ACTUAL_CONORMAL_LENGTH_C1_SAME_SQUARE_R2
open Filter
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- The pressure used at the projected root is C¹ on the smooth
continuation itself, not just on the active part of the root. -/
theorem other_end_actual_written_pairing_C1_on_same_continued_sheet
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f : SpaceModel → ℝ)
    (U : SpaceModel → SpaceModel) (x : SpaceModel)
    (hI : ∀ i j, ContDiffAt ℝ 1 (fun y => I y i j) x)
    (hf : ContDiffAt ℝ 2 f x) (hU : ContDiffAt ℝ 1 U x)
    (hQ : 0 < ∑ i : Ix3, fderiv ℝ f x (endUnitAxis i) *
      ∑ j : Ix3, I x i j * fderiv ℝ f x (endUnitAxis j)) :
    ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I f U) x := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m:=1) (by decide)
  have hN : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y (U y)) x := hD.clm_apply hU
  have hS := other_end_actual_conormal_length_C1_same_square I f x hI hf hQ
  have hS0 : otherEndWrittenConormalLength I f x ≠ 0 := by
    rw [other_end_actual_conormal_length_same_three_slots]
    exact (Real.sqrt_pos.mpr hQ).ne'
  have hEq : otherEndWrittenInwardPairing I f U =
      (fun y => fderiv ℝ f y (U y) / otherEndWrittenConormalLength I f y) := by
    funext y
    unfold otherEndWrittenInwardPairing
    rw [other_end_actual_conormal_length_same_three_slots]
  rw [hEq]
  exact hN.div hS hS0

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_pairing_C1_on_same_continued_sheet

