import TOD6_OTHER_END_ACTUAL_JOINT_CONSTRAINT_KERNEL_PRODUCT
import NULL_AREA_RESTRICTED_LABEL_JET_R3
open Set Function
namespace EMClassification
noncomputable section

/-- For the actual native Cartesian cut the common kernel of two
transverse constraint rows is a line, even though their gap can tend
to zero at infinity. This computation uses their actual product
equivalence, not a rank assumption on a second chart. -/
theorem other_end_actual_joint_constraint_native_kernel_dimension_one
    (A : SpaceModel →L[ℝ] (ℝ × ℝ))
    (J : (ℝ × ℝ) →L[ℝ] SpaceModel) (hJ : ∀ y, A (J y) = y) :
    Module.finrank ℝ A.ker = 1 := by
  obtain ⟨E,_,_,_⟩ := other_end_actual_joint_constraint_right_inverse_gives_same_kernel_product A J hJ
  have h := E.toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace_fin,Module.finrank_prod,Module.finrank_prod,Module.finrank_self] at h
  omega

end
end EMClassification
#print axioms EMClassification.other_end_actual_joint_constraint_native_kernel_dimension_one
