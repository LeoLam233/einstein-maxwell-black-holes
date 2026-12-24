import TOD2_FORWARD_KN_ACTUAL_THE_ACTUAL_TIME_KERNEL_OF_THE_VERTICAL_CURVATURE_TWO_FORM_FIXES_ITS_ENTIRE_MIXED_NORMAL_ROW_FROM_THE_SAME_SPATIAL_SHIFT_WITHOUT_AN_EXTRA_GAUSS_OR_LAPSE_ASSUMPTION_M97
import TOD2_FORWARD_KN_ACTUAL_THE_MOVING_FRAME_OF_THE_TRUE_LOCAL_ELECTROVAC_REPRESENTATIVE_HAS_VERTICAL_COMMUTATOR_EXACTLY_THE_NATIVE_CANONICAL_CURVA_HA2CF3A721A_M96
import TOD2_FORWARD_KN_ACTUAL_A_POINT_MATCHED_TRUE_ELECTROVAC_GAUGE_ON_A_REGULAR_ORIGINAL_ROOM_HAS_ITS_OWN_FULL_NATIVE_SMOOTH_LORENTZ_METRIC_AND_GENU_H005BD588E4_M94
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_KILLING_EXTERIOR_OF_THE_CANONICAL_SECTION_DIFFERS_FROM_THE_LOCAL_ELECTROVAC_KILLING_EXTERIOR_BY_EXACTLY_ITS_TRUE_STATIONARY_SQUARE_TIMES_THE_VERTICAL_TWO_FORM_M94
import TOD2_FORWARD_KN_ACTUAL_THE_ORIENTED_HORIZONTAL_MAGNETIC_CURVATURE_VECTOR_IN_ANY_GENUINE_ADAPTED_NORMAL_FRAME_IS_EXACTLY_B2_PLUS_Q_OVER_ITS_OWN_MASS_ON_THE_SAME_ELECTROVAC_SOURCE_ROOM_M101
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford StationaryRicci StationaryTransform StationaryRotation ChartCovariance KNConverse PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_true_canonical_horizontal_section_on_each_original_Ernst_room_has_in_its_actual_normal_tetrad_the_measured_Killing_exterior_of_a_real_local_electrovac_representative_minus_the_required_full_signed_shift_curl
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let Y:=fun _:E=>eAxis 0
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U K x
    ∃V:CanonicalRotationPrimitive Ω U K,V.angle t x=w x ∧
      ∀(J:FourMatrix) (N:ℝ) (X:V3),0<N → (∀i:Ix3,J 0 i.succ=0) → J *ᵥ horizontalFrameY N X=frameUnit 0 →
        ∀i:Ix3,(J.transpose*writtenKillingTwo G Y x*J) i.succ 0=
          (J.transpose*writtenKillingTwo (registeredAngleMetric g U V.angle t) Y x*J) i.succ 0-
            G x 0 0*cross3 X (actualRecoveryNativeCurvatureInTrueFrame C J) i/N:=by
  intro U t D w G Y C
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P x hx (safe x hx)
  let Q:FourMatrix:=fun i j=>realExteriorChart w x i j-(registeredPrimitiveTheta U K 0 x i j).re
  obtain ⟨V,mt,_,bas,met,br,zero,skew⟩:=kn_actual_every_original_room_supplies_a_single_genuine_electrovac_primitive_whose_point_matched_moving_frame_has_the_full_canonical_metric_germ_and_its_true_vertical_bracket_is_the_measured_spatial_curvature_with_all_time_rows_zero Ω g Er Φ F K P (fun z hz=>(safe z hz).ne') x hx un
  let r:=V.angle t
  let b:=fun z=>w z-r z
  let f:=knActualShiftedHorizontalBasis b
  let A:=registeredAngleMetric g U V.angle t
  have oo:=P.ernst.isOpen
  have ws:∀i,ContDiffOn ℝ ∞ (fun z=>w z i) Ω:=(actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F K P (fun z hz=>(safe z hz).ne')).1
  have db(i:Ix4):DifferentiableAt ℝ (fun z=>b z i) x:=
    (((ws i x hx).contDiffAt (oo.mem_nhds hx)).differentiableAt (by simp)).sub ((actual_canonical_primitive_reads Ω U K oo V x hx).2.2.1 t i)
  have at0:b x=0:=sub_eq_zero.mpr mt.symm
  have c0:= (kn_actual_at_a_true_point_matched_event_the_four_vertical_shear_fields_differentiate_to_the_four_real_scalar_partials_and_their_actual_Lie_bracket_is_the_antisymmetric_covector_jet_in_the_original_time_direction b x at0 db).2.2
  have curl(i j:Ix4):realExteriorChart b x i j=Q i j:=by
    have eq:realExteriorChart b x i j • f 0 x=Q i j • f 0 x:=(c0 i j).symm.trans (br i j)
    rw [show f 0 x=eAxis 0 from bas 0] at eq
    simpa [eAxis] using congrArg (fun v:E=>v 0) eq
  have time:∀ᶠ z in 𝓝 x,knActualShiftedHorizontalBasis b 0 z=eAxis 0:=by
    filter_upwards [oo.mem_nhds hx] with z hz
    have z0:b z 0=0:=sub_eq_zero.mpr ((actual_canonical_primitive_reads Ω U K oo V z hz).1 t).symm
    simp [knActualShiftedHorizontalBasis,z0]
  have gs:=(kn_actual_the_local_electrovac_representative_of_any_true_primitive_on_the_same_regular_original_Ernst_room_already_has_its_smooth_Lorentz_metric_and_actual_Levi_Civita_connection_at_every_native_point Ω g Er Φ F K P safe V).1
  have ext:writtenKillingTwo G Y x=writtenKillingTwo A Y x+G x 0 0 • Q:=by
    ext i j
    have e:=kn_actual_the_centered_horizontal_section_and_a_true_electrovac_room_have_different_Killing_exteriors_by_exactly_their_common_time_square_times_the_same_vertical_bracket_in_every_covariant_slot G A b x at0 db (fun k=>((gs 0 k x hx).contDiffAt (oo.mem_nhds hx)).differentiableAt (by simp)) time (fun k=>met 0 k) i j
    rw [curl] at e
    exact e
  have sq:Q.transpose= -Q:=by ext i j;exact skew j i
  refine ⟨V,mt,?_⟩
  intro J N X Np sp T i
  let L:=actualRecoveryNativeSpatialFrameBlock J
  have B:(J.transpose*Q*J).submatrix Fin.succ Fin.succ=L.transpose*C*L:=by
    ext k l
    exact kn_actual_the_true_spatial_block_of_an_arbitrary_four_tensor_in_any_adapted_frame_is_the_spatial_congruence_even_for_nonsymmetric_and_nonstationary_input_tensors J Q sp k l
  have rr:=kn_actual_a_physical_vertical_Killing_correction_measured_in_its_orthonormal_section_frame_has_the_entire_signed_curl_term_for_the_nonstatic_original_Dirac_lapse_row (writtenKillingTwo G Y x) (writtenKillingTwo A Y x) Q J N (G x 0 0) X Np zero sq T ext i
  change _=_-G x 0 0*cross3 X (horizontalCurvatureDensityRead 1 ((J.transpose*Q*J).submatrix Fin.succ Fin.succ)) i/N at rr
  rw [B] at rr
  exact rr

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_true_canonical_horizontal_section_on_each_original_Ernst_room_has_in_its_actual_normal_tetrad_the_measured_Killing_exterior_of_a_real_local_electrovac_representative_minus_the_required_full_signed_shift_curl
