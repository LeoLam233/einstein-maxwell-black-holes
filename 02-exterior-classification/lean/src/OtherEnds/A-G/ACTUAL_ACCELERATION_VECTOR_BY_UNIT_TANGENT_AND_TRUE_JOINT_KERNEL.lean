import TOD6_OTHER_END_ACTUAL_COALESCING_TWO_NORMALS_NATIVE_RIGHT_INVERSE
import TOD6_OTHER_END_ACTUAL_JOINT_CONSTRAINT_NATIVE_KERNEL_DIM_ONE
import TOD6_OTHER_END_ACTUAL_CORNER_NONZERO_PARAMETER_VELOCITY_R2
import TOD6_OTHER_END_ACTUAL_ONE_DIMENSIONAL_NATIVE_CORNER_KERNEL_HAS_NO_UNREAD_TANGENT
import TOD6_OTHER_END_ACTUAL_CORNER_COALESCENCE_RATES_R2
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Both true acceleration rows and the unit-speed equation already force
the exact acceleration vector. A third plane/spanning hypothesis is not
required: the residual is in the true one-dimensional joint kernel. -/
theorem other_end_actual_acceleration_exactly_from_native_kernel_and_unit_parameter
    (h : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ) (hSym : ∀ v w, h v w = h w v)
    (v w u a : SpaceModel) (K : ℝ) (hv : h v v=1) (hw : h w w=1)
    (hSum : h (v+w) (v+w)≠0) (hU : h u u=1)
    (hvu : h v u=0) (hwu : h w u=0) (hau : h a u=0) (hva : h v a=K) (hwa : h w a=K)
    (A : SpaceModel →L[ℝ] (ℝ × ℝ)) (hDim : Module.finrank ℝ A.ker=1)
    (hKer : ∀ z, h v z=0 → h w z=0 → A z=0) :
    a=(2*K/h (v+w) (v+w)) • (v+w) := by
  let s := v+w
  let k := 2*K/h s s
  have hvS : h v s = h s s/2 := by
    simp only [s,map_add,LinearMap.add_apply,hv,hw,hSym w v]
    ring
  have hwS : h w s = h s s/2 := by
    simp only [s,map_add,LinearMap.add_apply,hv,hw,hSym w v]
    ring
  have hMul : k*(h s s/2)=K := by
    change (2*K/h s s)*(h s s/2)=K
    field_simp [show h s s ≠ 0 from hSum]
  have hA := hKer (a-k • s)
    (by rw [map_sub,map_smul,smul_eq_mul,hva,hvS,hMul,sub_self])
    (by rw [map_sub,map_smul,smul_eq_mul,hwa,hwS,hMul,sub_self])
  have hUs : h u s = 0 := by rw [show s=v+w from rfl,map_add,hSym u v,hSym u w,hvu,hwu,add_zero]
  have hR : h u (a-k • s)=0 := by
    rw [map_sub,map_smul,smul_eq_mul,hSym u a,hau,hUs,mul_zero,sub_zero]
  exact sub_eq_zero.mp (other_end_actual_one_dimensional_kernel_has_no_unread_tangent
    A hDim u (a-k • s) (hKer u hvu hwu) hA (h u) hU hR)

end
end EMClassification
#print axioms EMClassification.other_end_actual_acceleration_exactly_from_native_kernel_and_unit_parameter
