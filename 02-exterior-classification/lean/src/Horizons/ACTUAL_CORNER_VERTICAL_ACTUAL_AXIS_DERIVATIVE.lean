import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_FIRST_JET_BASE_R4

open Set Filter Function
namespace EMClassification
noncomputable section

theorem original_corner_vertical_actual_axis_derivative
    (axis : SpaceModel) (P : SpaceModel → ℝ) (x : OriginalCornerVerticalDomain)
    (hb : DifferentiableAt ℝ P (originalCornerVerticalAffine axis x)) :
    fderiv ℝ (P ∘ originalCornerVerticalAffine axis) x (0,1) =
      fderiv ℝ P (originalCornerVerticalAffine axis x) axis := by
  let A := originalCornerVerticalAffine axis
  have hA : A (0,1) = axis := by
    exact (original_corner_vertical_affine_reads_actual_point axis 0 1).trans
      (by rw [one_smul,add_zero])
  have h := hb.hasFDerivAt.comp x A.hasFDerivAt
  change fderiv ℝ (P ∘ A) x (0,1) = fderiv ℝ P (A x) axis
  rw [h.fderiv]
  change fderiv ℝ P (A x) (A (0,1)) = _
  rw [hA]

end
end EMClassification
#print axioms EMClassification.original_corner_vertical_actual_axis_derivative
