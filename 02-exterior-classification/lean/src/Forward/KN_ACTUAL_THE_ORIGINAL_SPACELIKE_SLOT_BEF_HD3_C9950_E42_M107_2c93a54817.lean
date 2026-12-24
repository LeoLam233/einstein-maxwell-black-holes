import TOD2_FORWARD_KN_ACTUAL_EACH_ORIGINAL_ERNST_ROOM_MEASURES_ITS_NATIVE_AND_LOCAL_ELECTROVAC_KILLING_EXTERIORS_IN_THE_SAME_NORMAL_FRAME_WITH_THE_R_H38B48547AF_M102
import TOD2_FORWARD_KN_ACTUAL_THE_ACTUAL_LAPSE_DIFFERENTIAL_ON_THE_NATIVE_HORIZONTAL_TRIAD_USES_THE_UNALTERED_TRUE_SLICE_SHAPE_AND_THE_TRUE_NORMAL_KILLING_EXTERIOR_FROM_THE_ONE_ORIGINAL_ERNST_ROOM_M97
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_PRE_RIGIDITY_BRACKET_CORRECTIONS_TO_THE_STATIONARY_LAPSE_ROW_COMBINE_INTO_ONE_NEGATIVE_HALF_LAPSE_TIMES_THE_REAL_SHIFT_CROSS_CURVATURE_M96
import TOD2_FORWARD_KN_ACTUAL_EVERY_GENUINE_ELECTROVAC_REPRESENTATIVE_ALREADY_PAYS_THE_TWO_FULL_ROTATED_MAXWELL_CONTRIBUTIONS_TO_THE_ORIGINAL_KILLING_EXTERIOR_IN_EACH_SPATIAL_NORMAL_ROW_BEFORE_RIGIDITY_M96
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_SECOND_MAXWELL_CONTRACTION_SUPPLIES_ALL_ORIGINAL_HORIZONTAL_DP_AND_DB_ROWS_IN_THE_PREFERRED_FUTURE_TRIAD_BEFOR_H5802B0A33F_M97
import TOD2_FORWARD_KN_ACTUAL_THE_NATIVE_STATIONARY_TIME_SQUARE_IS_ITS_FULL_UNSCALED_SHIFT_NORM_MINUS_ITS_LAPSE_SQUARE_IN_THE_TRUE_ORTHOGONAL_FOUR_TETRAD_M105
import TOD2_FORWARD_KN_ACTUAL_THE_SIGNED_TWO_ORIGINAL_ELECTROMAGNETIC_CONTRIBUTIONS_TO_THE_TRUE_MIXED_KILLING_ROWS_USE_THE_SAME_NATIVE_MAXWELL_VALUES_IN_EVERY_GENUINE_POINT_MATCHED_GAUGE_M107
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "E" => SpaceTimeModel

theorem kn_actual_at_every_original_spacelike_horizontal_event_the_true_lapse_differential_is_the_signed_two_field_Killing_row_minus_the_genuine_corrected_shape_on_the_same_shift_and_minus_one_half_lapse_times_the_true_shift_curvature_cross
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (y:E) (hy:y∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U (fun _=>w) t
    let A:=readRealTwo (registeredAngleFirst U Φ F H (fun _=>w) t)
    let B:=readRealTwo (registeredAngleSecond U H (fun _=>w) t)
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let X:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp
    let c:=actualRecoveryNativeCurvatureInTrueFrame (C y) J
    let K:=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J y
    let N:=restMassTrueGraphLapse G
    let q:=writtenAngleQFirst (U y) (Φ y) t
    let z:=writtenAngleQSecond (U y) t
    let I:=actualPairElectricWritten A y J
    let I':=actualPairMagneticWritten G A y J 1
    let E₂:=actualPairElectricWritten B y J
    let B₂:=actualPairMagneticWritten G B y J 1
    (∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v) →
      (fun i:Ix3=>fderiv ℝ N y (WithLp.toLp 2 (J *ᵥ frameUnit i.succ)))=
        (-(z.re)) • E₂-matrixAt K X-z.im • B₂-pRaw q.re q.im I I'-(N y/2) • cross3 X c:=by
  intro U t w G A B C J L X c K N q z I I' E₂ B₂ pos
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe y hy pos
  obtain ⟨np,plus,gram,sp,normJ,_⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G y conn lor sy pos
  let ν:=restMassTrueGraphNormal G y
  have lu:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J 1 (by simpa only [one_mul] using plus) sp
  have hd:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y conn lor sy pos).1
  obtain ⟨_,_,unit,low⟩:=rest_mass_true_graph_normal_really_future_and_unit G y conn lor hd
  have qn:=rest_mass_foliation_normal_covector_reads_time G (restMassTrueGraphNormal G) N y ν low
  change chartB G y ν ν= -N y*ν 0 at qn
  rw [unit] at qn
  have nu:ν 0=(N y)⁻¹:=by apply (mul_right_inj' np.ne').mp;rw [mul_inv_cancel₀ np.ne'];linarith only [qn]
  have time:=kn_actual_the_original_stationary_time_axis_is_the_image_of_the_full_shift_and_lapse_in_every_point_matched_normal_tetrad_with_its_own_spatial_shift J (N y) np ν (actualRecoveryTrueProductShift G y) nu sp normJ (fun _=>rfl) lu
  change J *ᵥ horizontalFrameY (N y) X=frameUnit 0 at time
  have met:G y 0 0=sq3 X-(N y)^2:=kn_actual_the_original_metric_time_time_slot_is_exactly_the_full_shift_norm_minus_lapse_square_in_any_true_stationary_lorentz_tetrad (G y) J (N y) X gram time
  obtain ⟨V,vm,read⟩:=kn_actual_a_true_canonical_horizontal_section_on_each_original_Ernst_room_has_in_its_actual_normal_tetrad_the_measured_Killing_exterior_of_a_real_local_electrovac_representative_minus_the_required_full_signed_shift_curl Ω g Er Φ F H P safe y hy
  let Gv:=registeredAngleMetric g U V.angle t
  let Y:=fun _:E=>eAxis 0
  let rG:=fun i:Ix3=>(J.transpose*writtenKillingTwo G Y y*J) i.succ 0
  let rV:=fun i:Ix3=>(J.transpose*writtenKillingTwo Gv Y y*J) i.succ 0
  have mix(i:Ix3):rV i/2= -(-z.re)*E₂ i+z.im*B₂ i+q.re*I i+q.im*I' i:=by
    rw [neg_neg]
    exact kn_actual_every_genuine_electrovac_primitive_matching_the_original_canonical_horizontal_gauge_at_a_single_event_has_its_mixed_Killing_exterior_rows_priced_by_the_actual_canonical_Maxwell_fields_in_the_same_oriented_normal_tetrad Ω g Er Φ F H P safe y hy V vm J plus gram i
  let Ks:=L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L
  have shape(i j:Ix3):Ks i j=K i j+knActualHalfSymmetricShiftCrossCurvaturePrice (N y) X c i j:=by
    change Ks i j=(Ks i j-knActualHalfSymmetricShiftCrossCurvaturePrice (N y) X c i j)+_
    ring
  have unitRow:=kn_actual_the_true_unintegrated_spatial_lapse_in_each_regular_original_Ernst_chart_has_its_full_normal_coordinate_lapse_derivative_and_ordinary_original_slice_shape_before_any_rigidity Ω g Er Φ F H P safe y hy pos
  exact kn_actual_the_native_true_stationary_lapse_gradient_in_its_same_spatial_orthonormal_frame_uses_the_corrected_horizontal_second_form_and_pays_exactly_the_required_negative_half_lapse_shift_curl_term_before_zero_cost (N y) (G y 0 0) (-z.re) z.im q.re q.im X c E₂ B₂ I I' _ rG rV Ks K np met shape (read J (N y) X np sp time) unitRow mix

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_at_every_original_spacelike_horizontal_event_the_true_lapse_differential_is_the_signed_two_field_Killing_row_minus_the_genuine_corrected_shape_on_the_same_shift_and_minus_one_half_lapse_times_the_true_shift_curvature_cross
