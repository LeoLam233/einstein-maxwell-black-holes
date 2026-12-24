
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SHIFTED_FOUR_CARTESIAN_CHART_R3
import TOD2_REALIZATION_ACTUAL_CONSTANT_TIME_NATIVE_SECOND_FUNDAMENTAL_STATIONARY_R4

/-! The written stationary metric derivatives are exactly the same
spatial Frechet derivatives of their Cartesian cut restrictions.
The temporal derivative vanishes on every actual point. -/
namespace EMClassification.KNConverse
open Set Function ConverseGlue MPCenters
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation "E" => SpaceTimeModel

theorem kn_actual_cartesian_projection_of_same_axes (τ:ℝ) (x:SpaceModel) (i:Ix3) :
    knActualCartesianSpatialCL (eAxis 0)=0 ∧
    knActualCartesianSpatialCL (eAxis i.succ)=endUnitAxis i ∧
    knActualCartesianSpatialCL (originalActualAffineCartesianTimeSlice τ x)=x := by
  have q : knActualCartesianSpatialCL (eAxis 0)=0:=by
    ext j
    change (eAxis 0) j.succ=0
    simp [eAxis,Fin.succ_ne_zero]
  refine ⟨q,?_,?_⟩
  · ext j
    change (eAxis i.succ) j.succ=(endUnitAxis i) j
    simp [eAxis,endUnitAxis,eq_comm]
  · unfold originalActualAffineCartesianTimeSlice
    rw [map_add,map_smul,q,smul_zero,zero_add]
    rw [mp_actual_Euclidean_assemble_same_spatial_rows]
    ext a
    change normMPNativeSpatialProjection (actualMPAssembleCartesian (0,WithLp.ofLp x)) a=x a
    exact congrFun (actual_mp_assemble_cartesian_reads_both_true_coordinates (0,WithLp.ofLp x)).2 a

theorem kn_actual_stationary_Cartesian_written_derivative_reads_its_same_native_cut
    (U:SpaceModel→ℝ) (τ:ℝ) (x:SpaceModel) (D:DifferentiableAt ℝ U x) :
    let y:=originalActualAffineCartesianTimeSlice τ x
    chartPartial (U ∘ knActualCartesianSpatialCL) y 0=0 ∧
    ∀i:Ix3,chartPartial (U ∘ knActualCartesianSpatialCL) y i.succ=fderiv ℝ U x (endUnitAxis i) := by
  intro y
  have X:knActualCartesianSpatialCL y=x:=(kn_actual_cartesian_projection_of_same_axes τ x 0).2.2
  have V:DifferentiableAt ℝ U (knActualCartesianSpatialCL y):=X.symm ▸ D
  have u:=V.hasFDerivAt.comp y (knActualCartesianSpatialCL.hasFDerivAt :
    HasFDerivAt knActualCartesianSpatialCL knActualCartesianSpatialCL y)
  unfold chartPartial
  constructor
  · rw [u.fderiv]
    change fderiv ℝ U (knActualCartesianSpatialCL y) (knActualCartesianSpatialCL (eAxis 0))=0
    rw [(kn_actual_cartesian_projection_of_same_axes τ x 0).1,map_zero]
  · intro i
    rw [u.fderiv]
    change fderiv ℝ U (knActualCartesianSpatialCL y) (knActualCartesianSpatialCL (eAxis i.succ))=_
    rw [X,(kn_actual_cartesian_projection_of_same_axes τ x i).2.1]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_cartesian_projection_of_same_axes
#print axioms EMClassification.KNConverse.kn_actual_stationary_Cartesian_written_derivative_reads_its_same_native_cut
