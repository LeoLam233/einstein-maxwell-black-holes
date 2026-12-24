import TOD6_OTHER_END_ACTUAL_EXISTING_ROOT_FIXED_PRESSURE_NORM
import TOD6_OTHER_END_ACTUAL_SECTION_LEVEL_ZERO_PAIRING_OPERATOR_R3
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- A native smooth root lift in the exact chosen projected direction.
Its derivative takes the actual affine graph form and has the same
operator price as the pointwise distance bound. -/
theorem other_end_actual_written_root_section_has_native_first_jet_price
    (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (x : SpaceModel)
    (s : LabelPlane → ℝ) (y : LabelPlane) (hS : DifferentiableAt ℝ s y)
    (B : ℝ) (hB : ‖fderiv ℝ s y‖ ≤ B) :
    let A := fun z : LabelPlane => x + E (z,s z)
    let D := E.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ LabelPlane).prod (fderiv ℝ s y))
    HasFDerivAt A D y ∧ ‖fderiv ℝ A y‖ ≤ ‖E.toContinuousLinearMap‖ * max 1 B := by
  intro A D
  have hDer : HasFDerivAt A D y :=
    (E.toContinuousLinearMap.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hS.hasFDerivAt)).const_add x
  refine ⟨hDer,?_⟩
  rw [hDer.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)))
  intro w
  change ‖E (w,fderiv ℝ s y w)‖ ≤ _
  calc
    _ ≤ ‖E.toContinuousLinearMap‖ * ‖(w,fderiv ℝ s y w)‖ := E.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖E.toContinuousLinearMap‖ * (max 1 B * ‖w‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Prod.norm_def]
      apply max_le_iff.mpr
      constructor
      · calc
          ‖w‖ = 1 * ‖w‖ := by rw [one_mul]
          _ ≤ max 1 B * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · exact ((fderiv ℝ s y).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hB.trans (le_max_right _ _)) (norm_nonneg _))
    _ = _ := (mul_assoc _ _ _).symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_root_section_has_native_first_jet_price
