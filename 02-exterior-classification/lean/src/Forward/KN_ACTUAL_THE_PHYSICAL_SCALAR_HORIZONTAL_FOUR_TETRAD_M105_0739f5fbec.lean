import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_HORIZONTAL_MAXWELL_ELECTRIC_DIVERGENCE_IN_THE_ORIGINAL_SPATIAL_METRIC_IS_ITS_OWN_CURVATURE_VECTOR_APPLIED_TO_THE_GRADIENT_OF_THE_ACTUAL_SECOND_MAGNETIC_POTENTIAL_M102
import integration_tod3.SpinActualOuterGraphShiftFrame
import TOD2_FORWARD_KN_ACTUAL_THE_UNIQUE_NATIVE_POSITIVE_TRIANGULAR_SPIN_FRAME_OF_THE_REAL_SECTION_AND_THE_TRUE_GRAPH_NORMAL_FORM_A_SINGLE_FUTURE_HOD_HD641CF5D48_M94
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryTransform
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_genuine_signed_covector_of_any_original_spacetime_scalar_on_one_clock_slice_acts_on_the_same_physical_current_in_spatial_and_in_full_orthonormal_coordinates
    (τ:ℝ) (x:SpaceModel) (J:FourMatrix) (time:∀i:Ix3,J 0 i.succ=0)
    (a:E→ℝ) (smooth:DifferentiableAt ℝ a (restTimeWrittenSlice τ x)) (c:V3):
    let y:=restTimeWrittenSlice τ x
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let b:=a∘restTimeWrittenSlice τ
    let v:=fun i:Ix3=>fderiv ℝ a y (WithLp.toLp 2 (J *ᵥ frameUnit i.succ))
    L.transpose *ᵥ actualNativeScalarAxisDifferential b x=v ∧
      dot3 (L *ᵥ c) (actualNativeScalarAxisDifferential b x)=dot3 c v:=by
  intro y L b v
  have ax(i:Ix3):actualNativeScalarAxisDifferential b x i=fderiv ℝ a y (eAxis i.succ):=
    rest_actual_on_same_slice_spatial_derivative a τ x smooth i
  have col(i:Ix3):WithLp.toLp 2 (J *ᵥ frameUnit i.succ)=(∑j:Ix3,L j i • eAxis j.succ:E):=by
    let w:E:=WithLp.toLp 2 (J *ᵥ frameUnit i.succ)
    have read(k:Ix4):w k=J k i.succ:=by
      change (J *ᵥ frameUnit i.succ) k=_
      simp [Matrix.mulVec,dotProduct,frameUnit,Pi.single_apply,mul_ite]
    have d:=sum_smul_eAxis w
    rw [Fin.sum_univ_succ] at d
    change w=∑j:Ix3,J j.succ i.succ • eAxis j.succ
    simpa only [read,time,zero_smul,zero_add] using d.symm
  have same:L.transpose *ᵥ actualNativeScalarAxisDifferential b x=v:=by
    funext i
    change (∑j:Ix3,L j i*actualNativeScalarAxisDifferential b x j)=
      fderiv ℝ a y (WithLp.toLp 2 (J *ᵥ frameUnit i.succ))
    rw [col,map_sum]
    simp only [ax,map_smul,smul_eq_mul]
  have comm(u w:V3):dot3 u w=dot3 w u:=by unfold dot3;ring
  refine ⟨same,?_⟩
  rw [comm (L *ᵥ c),←actual_spin_transpose_pairing_mulVec,same,comm v]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_signed_covector_of_any_original_spacetime_scalar_on_one_clock_slice_acts_on_the_same_physical_current_in_spatial_and_in_full_orthonormal_coordinates
