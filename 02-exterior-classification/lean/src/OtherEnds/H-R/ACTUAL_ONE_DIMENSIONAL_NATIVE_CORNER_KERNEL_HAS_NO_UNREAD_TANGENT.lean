import TOD6_OTHER_END_ACTUAL_COALESCING_TWO_NORMALS_NATIVE_RIGHT_INVERSE
import TOD6_OTHER_END_ACTUAL_JOINT_CONSTRAINT_NATIVE_KERNEL_DIM_ONE
import TOD6_OTHER_END_ACTUAL_CORNER_NONZERO_PARAMETER_VELOCITY_R2
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- A vector in the one-dimensional actual joint constraint kernel is
determined by its pairing with one nonzero tangent. -/
theorem other_end_actual_one_dimensional_kernel_has_no_unread_tangent
    (A : SpaceModel →L[ℝ] (ℝ × ℝ)) (hDim : Module.finrank ℝ A.ker = 1)
    (u r : SpaceModel) (hU : A u=0) (hR : A r=0)
    (L : SpaceModel →ₗ[ℝ] ℝ) (hu : L u=1) (hr : L r=0) : r=0 := by
  let u' : A.ker := ⟨u,hU⟩
  let r' : A.ker := ⟨r,hR⟩
  let E : ℝ ≃ₗ[ℝ] ↥A.ker :=
    LinearEquiv.ofFinrankEq ℝ ↥A.ker ((Module.finrank_self ℝ).trans hDim.symm)
  have hNe : E.symm u' ≠ 0 := by
    intro hh
    have hU' : u'=0 := E.symm.injective (by rw [hh,map_zero])
    have hz : u=0 := congrArg Subtype.val hU'
    rw [hz,map_zero] at hu
    exact zero_ne_one hu
  let b := E.symm r' / E.symm u'
  have hEq : r'=b • u' := by
    apply E.symm.injective
    rw [map_smul,smul_eq_mul]
    exact (div_mul_cancel₀ _ hNe).symm
  have hV : r=b • u := congrArg Subtype.val hEq
  rw [hV,map_smul,smul_eq_mul,hu,mul_one] at hr
  rw [hV,hr,zero_smul]

end
end EMClassification
#print axioms EMClassification.other_end_actual_one_dimensional_kernel_has_no_unread_tangent
