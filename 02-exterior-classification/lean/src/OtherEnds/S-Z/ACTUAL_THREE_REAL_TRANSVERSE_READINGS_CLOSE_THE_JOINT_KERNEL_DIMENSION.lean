import TOD6_OTHER_END_ACTUAL_COALESCING_TWO_NORMALS_NATIVE_RIGHT_INVERSE
import TOD6_OTHER_END_ACTUAL_JOINT_CONSTRAINT_NATIVE_KERNEL_DIM_ONE
import TOD6_OTHER_END_ACTUAL_CORNER_NONZERO_PARAMETER_VELOCITY_R2
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Three true transverse readings determine both corrected right-inverse
columns; the common kernel is exactly one-dimensional in the native cut. -/
theorem other_end_actual_native_pair_of_transverse_rows_has_a_one_dimensional_common_kernel
    (F G : SpaceModel →L[ℝ] ℝ) (u w : SpaceModel)
    (hFu : F u=1) (hGu : G u=0) (hGw : G w=1) :
    ∃ A : SpaceModel →L[ℝ] (ℝ × ℝ), Module.finrank ℝ A.ker=1 ∧
      ∀ z, A z = (F z,G z) := by
  let w' := w - (F w) • u
  have hFw : F w'=0 := by simp [w',hFu]
  have hGw' : G w'=1 := by simp [w',hGu,hGw]
  let A := F.prod G
  let J := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w'
  have hJ (y : ℝ × ℝ) : A (J y)=y := by
    change (F (y.1 • u + y.2 • w'),G (y.1 • u + y.2 • w')) = y
    simp only [map_add,map_smul,smul_eq_mul,hFu,hGu,hFw,hGw',mul_one,mul_zero,add_zero,zero_add,Prod.mk.eta]
  exact ⟨A,other_end_actual_joint_constraint_native_kernel_dimension_one A J hJ,fun _ => rfl⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_pair_of_transverse_rows_has_a_one_dimensional_common_kernel
