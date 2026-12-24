import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_FARADAY_FROM_SAME_FIVE_SLOTS_R3
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_DYONIC_PENCIL_R3

/-! The actual RN Maxwell 2-form in the global shifted Cartesian chart
is Q/r² dr∧dt. The equality includes both polar axes. -/
namespace EMClassification.KNConverse
open Set Function ConverseGlue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
local notation "E" => SpaceTimeModel

theorem kn_actual_electric_zero_spin_pencil_is_radial_time_wedge_on_all_true_slots
    (r Q:ℝ) (r0:r≠0) (n:Spatial) (u v:KNModelVelocity) :
    knNativeDyonicPencil 0 r Q 0 n u v=
      Q/r^2*(u.1.2*v.1.1-v.1.2*u.1.1) := by
  have L:knNativeElectricWeightDerivative 0 r (n 2)=(r^2)⁻¹ • knActualVelocityRadius:=by
    simp [knNativeElectricWeightDerivative,knNativeSigma]
    congr 1
    field_simp [r0]
  simp [knNativeDyonicPencil,knNativeElectricPencil,knNativeEtaExteriorDerivative,
    kn_same_native_wedge_true_evaluation,knActualVelocityEta,L,knActualVelocityTime,knActualVelocityRadius,smul_eq_mul]
  ring

theorem kn_actual_cartesian_electric_zero_spin_exact_measured_radial_wedge
    (K:Parameters) (a:K.spin=0) (Q:ℝ) (z u v:E) :
    let x:=knActualCartesianSpatialCL z
    let n:=WithLp.ofLp (originalActualEuclideanDirection x)
    let dr:=fun w:E=>spatialDot n (WithLp.ofLp (knActualCartesianSpatialCL w))
    knActualCartesianFaradayNativeRows K Q 0 z u v=
      Q/(‖x‖+K.M)^2*(dr u*(axisRead 0 v)-dr v*(axisRead 0 u)) := by
  intro x n dr
  have rr:‖x‖+K.M≠0:=by have :=K.mass_pos;positivity
  unfold knActualCartesianFaradayNativeRows
  rw [a,kn_actual_electric_zero_spin_pencil_is_radial_time_wedge_on_all_true_slots _ _ rr]
  rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_electric_zero_spin_pencil_is_radial_time_wedge_on_all_true_slots
#print axioms EMClassification.KNConverse.kn_actual_cartesian_electric_zero_spin_exact_measured_radial_wedge
