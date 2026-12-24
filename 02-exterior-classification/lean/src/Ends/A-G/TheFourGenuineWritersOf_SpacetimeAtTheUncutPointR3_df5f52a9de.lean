import C30RSeatEndsTheSameTrueCorotatingDilatedEventReadsBothOriginalPhysicalFourTensorsByExactlyTheComposedNativeJacobianInsideEveryRealPositiveReceivingRoomR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M:Type*}[TopologicalSpace M][ChartedSpace E M]

/-- This uses the determinant of the real physical pullback on the exact
point, not regularity of a putative extension at a missing corner. -/
theorem the_nondegenerate_value_of_the_actual_written_four_tensor_makes_the_same_original_material_map_injective_on_its_own_native_tangent_columns
 (X:E→M)(g:MetricField M)(z:E)(rank:(restMassActualNativeSpacetimeTensorPull X g z).det≠0):
 Injective (mfderiv NativeSpaceTimeModel STModel X z):=by
 classical
 let A:=restMassActualNativeSpacetimeTensorPull X g z
 let D:=mfderiv NativeSpaceTimeModel STModel X z
 have row(u:E)(i:Ix4):(A *ᵥ (fun j:Ix4=>u j)) i=g (X z) (D (eAxis i)) (D u):=by
   change (∑j:Ix4,A i j*u j)=_
   let lc:E→L[ℝ]ℝ:=(g (X z) (D (eAxis i))).comp (D:E→L[ℝ]TVec (X z))
   have su:lc u=∑j:Ix4,u j*lc (eAxis j):=calc
     lc u=lc (∑j:Ix4,u j • eAxis j):=congrArg lc (sum_smul_eAxis u).symm
     _=∑j:Ix4,u j*lc (eAxis j):=by rw [map_sum];simp only [map_smul,smul_eq_mul]
   change (∑j:Ix4,A i j*u j)=lc u
   rw [su]
   apply Finset.sum_congr rfl
   intro j _
   change g (X z) (D (eAxis i)) (D (eAxis j))*u j=u j*g (X z) (D (eAxis i)) (D (eAxis j))
   exact mul_comm _ _
 intro u₀ v₀ uv
 let u:E:=u₀
 let v:E:=v₀
 change u=v
 change D u=D v at uv
 have matchRows:A *ᵥ (fun j:Ix4=>u j)=A *ᵥ (fun j:Ix4=>v j):=by
   funext i
   rw [row,row];exact congrArg (g (X z) (D (eAxis i))) uv
 have back:=congrArg (fun k:Ix4→ℝ=>A⁻¹ *ᵥ k) matchRows
 change A⁻¹ *ᵥ (A *ᵥ (fun j:Ix4=>u j))=A⁻¹ *ᵥ (A *ᵥ (fun j:Ix4=>v j)) at back
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr rank),Matrix.one_mulVec,Matrix.one_mulVec] at back
 apply PiLp.ext
 intro j
 exact congrFun back j
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_nondegenerate_value_of_the_actual_written_four_tensor_makes_the_same_original_material_map_injective_on_its_own_native_tangent_columns
