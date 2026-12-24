
import TOD2_REALIZATION_ACTUAL_NATIVE_METRIC_MATRIX_SIGN_FROM_SAME_FRAME_R2
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_WRITTEN_METRIC_PHYSICAL_PULL_R3
import TOD2_REALIZATION_ACTUAL_GLOBAL_SMOOTH_HOMEOMORPH_TRANSPORT_EQUIV_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_EXTERIOR_GLOBAL_HYPERBOLICITY_R9

/-! Both the compact radial denominator and the native Lorentz
determinant keep their physical signs throughout the original exterior. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1720000
local notation "E" => SpaceTimeModel

theorem kn_actual_compact_radial_delta_positive_in_entire_Cartesian_exterior
    (P:Parameters) (z:knActualShiftedFourCartesianOpen P) :
    0<knActualShiftedCompactDelta P (‖spatialOf z.val‖⁻¹) := by
  let R:=‖spatialOf z.val‖
  let r:=R+P.M
  have hr₀:outer P-P.M<R:=by
    have h:=z.property
    change outer P-P.M<‖knActualCartesianSpatialCL z.val‖ at h
    rwa [kn_actual_shifted_Cartesian_spatial_projection_is_published] at h
  have hr:outer P<r:=by unfold r;linarith only [hr₀]
  have R₀:0<R:=(sub_nonneg.mpr (kn_original_root_exact_and_nonnegative P (outer P)).2.2).trans_lt hr₀
  have B:0<radialDelta P r:=
    (kn_original_bl_exterior_positivity_and_radial_cap P r 0 hr le_rfl zero_le_one).2.1
  have Eq : R⁻¹^2*radialDelta P r=knActualShiftedCompactDelta P R⁻¹ := by
    unfold r radialDelta radialA knActualShiftedCompactDelta
    field_simp [R₀.ne']
    ring
  rw [←Eq]
  exact mul_pos (sq_pos_of_pos (inv_pos.mpr R₀)) B

theorem kn_actual_same_Cartesian_written_metric_true_det_negative
    (P:Parameters) (z:knActualShiftedFourCartesianOpen P) :
    (knActualCompactWrittenMetric P z.val).det<0 := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let a:=(knActualCartesianWrite P).symm
  obtain ⟨s,t⟩:=kn_actual_entire_Cartesian_write_and_inverse_are_smooth P
  let J:E≃L[ℝ]E:=originalActualSmoothHomeomorphDerivativeEquiv a t s z
  apply original_actual_native_metric_matrix_negative_det (knActualNativeBLMetric P)
    (kn_actual_original_native_BL_exterior_is_globally_hyperbolic P).2.1 (a z)
    (knActualCompactWrittenMetric P) z.val J
  exact kn_actual_compact_cartesian_written_metric_reads_native_pull P z
    (kn_actual_compact_radial_delta_positive_in_entire_Cartesian_exterior P z).ne'

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_compact_radial_delta_positive_in_entire_Cartesian_exterior
#print axioms EMClassification.KNConverse.kn_actual_same_Cartesian_written_metric_true_det_negative
