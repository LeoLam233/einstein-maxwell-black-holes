import TOD2_FORWARD_KN_ACTUAL_ON_ANY_GENUINE_HORIZONTAL_SECTION_WITH_ITS_ORIGINAL_CONTACT_BOUND_ALL_ORIGINAL_MAXWELL_AND_CURVATURE_AND_SHAPE_SLOTS_OF_THE_DIRAC_BULK_ARE_CONSTRUCTED_BEFORE_RIGIDITY_M101
import integration_tod3.SpinActualSpatialChartScalar
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 SpinClifford PairedGeometry RestHarmonic StationaryTransform StationaryRicci
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_corrected_horizontal_shape_in_the_actual_positive_source_spin_tetrad_has_exactly_the_true_inverse_metric_trace_of_the_original_section_shape_before_its_curvature_vanishes
    (G:Cov2) (C:E→M3) (y:E) (conn:MetricConnectionAt G y) (lor:(G y).det<0)
    (sy:(G y).transpose=G y) (pos:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v):
    let h:=restMassPhysicalSpatialBlock G y
    let J:=knActualNativeHorizontalSpinTetrad G y
    let K:=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J y
    let K₀:=knActualNativeOriginalSliceCoordinateShape G y
    (∑i:Ix3,K i i)=Matrix.trace (h⁻¹*K₀):=by
  intro h J K K₀
  let L:=actualRecoveryNativeSpatialFrameBlock J
  let N:=restMassTrueGraphLapse G y
  let X:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp
  let c:=actualRecoveryNativeCurvatureInTrueFrame (C y) J
  obtain ⟨np,_,_,_,_,ff⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G y conn lor sy pos
  have sym(i j:Ix3):h i j=h j i:=congrFun (congrFun sy j.succ) i.succ
  have hd:=actual_native_spin_h_det_unit h sym pos
  have f:L=actualSpinFrame h:=ff
  have read:h*(L*L.transpose)=1:=by rw [f];exact (actual_spin_dual_frame_reads_metric h sym pos).1
  have inv:L*L.transpose=h⁻¹:=by
    have q:=congrArg (fun B:SpinRealMatrix=>h⁻¹*B) read
    change h⁻¹*(h*(L*L.transpose))=h⁻¹*1 at q
    simpa only [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,Matrix.one_mul,Matrix.mul_one] using q
  have mz:=(kn_actual_the_half_symmetrized_shift_cross_curvature_shape_correction_has_zero_trace_and_exact_physical_square_on_the_strictly_positive_lapse_region N np X c).2.1
  change (∑i:Ix3,(L.transpose*K₀*L-knActualHalfSymmetricShiftCrossCurvaturePrice N X c) i i)=_
  simp only [Matrix.sub_apply,Finset.sum_sub_distrib,mz,sub_zero]
  change Matrix.trace (L.transpose*K₀*L)=Matrix.trace (h⁻¹*K₀)
  rw [Matrix.trace_mul_comm (L.transpose*K₀) L,←Matrix.mul_assoc,inv]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_corrected_horizontal_shape_in_the_actual_positive_source_spin_tetrad_has_exactly_the_true_inverse_metric_trace_of_the_original_section_shape_before_its_curvature_vanishes
