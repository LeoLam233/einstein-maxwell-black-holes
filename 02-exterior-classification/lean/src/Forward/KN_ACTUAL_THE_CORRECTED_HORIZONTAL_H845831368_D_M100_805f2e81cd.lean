import TOD2_FORWARD_KN_ACTUAL_THE_VERTICAL_BRACKET_SECOND_FORM_PRICE_IN_ARBITRARY_NATIVE_SPATIAL_COORDINATES_IS_THE_CORRECTLY_ORIENTED_HALF_SYMMETRIC_H662099D69F_M97
import TOD2_FORWARD_KN_ACTUAL_A_POINT_MATCHED_TRUE_ELECTROVAC_GAUGE_ON_A_REGULAR_ORIGINAL_ROOM_HAS_ITS_OWN_FULL_NATIVE_SMOOTH_LORENTZ_METRIC_AND_GENU_H005BD588E4_M94
import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_GENUINE_DIRAC_SLOT_MEASURES_THE_ORIGINAL_TRANSFORMED_SHAPE_BOTH_MAXWELL_FIELDS_AND_SECTION_CURVATURE_WITHOUT_A_HCC23154665_M90
import TOD2_FORWARD_KN_ACTUAL_THE_MOVING_FRAME_OF_THE_TRUE_LOCAL_ELECTROVAC_REPRESENTATIVE_HAS_VERTICAL_COMMUTATOR_EXACTLY_THE_NATIVE_CANONICAL_CURVA_HA2CF3A721A_M96
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryRicci StationaryTransform StationaryPrimitive ChartCovariance PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_true_Levi_Civita_of_the_point_matched_electrovac_representation_gives_the_pre_rigidity_corrected_second_form_of_that_same_horizontal_section_in_all_actual_orthonormal_frames_without_either_a_curvature_or_a_shape_registration
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F B)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let h:=restMassPhysicalSpatialBlock G x
    let ν:=restMassTrueGraphNormal G x
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U B
    (∀u:Ix3→ℝ,u≠0→0<spinPhysicalQuadratic h u) →
    ∃V:CanonicalRotationPrimitive Ω U B,
      let A:=registeredAngleMetric g U V.angle t
      let e:=knActualShiftedHorizontalBasis (fun z=>w z-V.angle t z)
      let H:=fun i j:Ix3=>chartB A x (normChartNabla A (e j.succ) x (e i.succ x)) ν
      let S:Matrix Ix3 Ix3 ℝ:=fun i j=> -(H i j+H j i)/2
      V.angle t x=w x ∧ MetricConnectionAt A x ∧
      ∀J:FourMatrix,ηLorentzFour=J.transpose*G x*J → 0<J.det → (∀i:Ix3,J 0 i.succ=0) →
        let L:=actualRecoveryNativeSpatialFrameBlock J
        L.transpose*S*L=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J x:=by
  intro U t D w G h ν C pos
  let X:=actualRecoveryTrueProductShift G x
  let N:=restMassTrueGraphLapse G x
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F B P x hx (safe x hx)
  obtain ⟨V,mt,reg,matchAt,met,br,no,sk⟩:=kn_actual_every_original_room_supplies_a_single_genuine_electrovac_primitive_whose_point_matched_moving_frame_has_the_full_canonical_metric_germ_and_its_true_vertical_bracket_is_the_measured_spatial_curvature_with_all_time_rows_zero Ω g Er Φ F B P (fun z hz=>(safe z hz).ne') x hx un
  let A:=registeredAngleMetric g U V.angle t
  let e:=knActualShiftedHorizontalBasis (fun z=>w z-V.angle t z)
  let Q:FourMatrix:=fun i j=>realExteriorChart w x i j-(registeredPrimitiveTheta U B 0 x i j).re
  let H:=fun i j:Ix3=>chartB A x (normChartNabla A (e j.succ) x (e i.succ x)) ν
  let S:Matrix Ix3 Ix3 ℝ:=fun i j=> -(H i j+H j i)/2
  have vc:MetricConnectionAt A x:=(kn_actual_the_local_electrovac_representative_of_any_true_primitive_on_the_same_regular_original_Ernst_room_already_has_its_smooth_Lorentz_metric_and_actual_Levi_Civita_connection_at_every_native_point Ω g Er Φ F B P safe V).2.2.2 x hx
  obtain ⟨gc,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F B P safe x hx pos
  have hd:0<h.det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G x gc lor sy pos).1
  obtain ⟨np,_,_,lower⟩:=rest_mass_true_graph_normal_really_future_and_unit G x gc lor hd
  have ns(k:Ix3):ν k.succ= -X k/N:=by
    have hn:N≠0:=np.ne'
    change ν k.succ= -(-N*ν k.succ)/N
    apply (eq_div_iff hn).mpr
    ring
  let K:=knActualNativeOriginalSliceCoordinateShape G x
  let Z:V3:=C x *ᵥ X.ofLp
  have V₀(i j:Ix3):chartB G x (normChartNabla G (fun _=>eAxis j.succ) x (eAxis i.succ)) ν= -K i j:=by
    rw [gc.symm]
    have z:=rest_mass_foliation_normal_covector_reads_time G (restMassTrueGraphNormal G) (restMassTrueGraphLapse G) x (normChartNabla G (fun _=>eAxis j.succ) x (eAxis i.succ)) lower
    change chartB G x ν _= -N*_ at z
    rw [z]
    have dc:fderiv ℝ (fun _:E=>eAxis j.succ) x=0:=(hasFDerivAt_const (eAxis j.succ) x).fderiv
    unfold normChartNabla
    rw [dc,zero_apply,zero_add,chartGamma_axes]
    change -N*christoffel G x 0 i.succ j.succ= -(N*christoffel G x 0 i.succ j.succ)
    ring
  have ks(i j:Ix3):K j i=K i j:=by
    have z:=congrArg (fun v:E=>v 0) (gc.torsion (eAxis j.succ) (eAxis i.succ))
    change chartGamma G x (eAxis j.succ) (eAxis i.succ) 0=chartGamma G x (eAxis i.succ) (eAxis j.succ) 0 at z
    rw [chartGamma_axes,chartGamma_axes] at z
    exact congrArg (fun v:ℝ=>N*v) z
  have cov(i:Ix3):G x 0 i.succ=(h *ᵥ X.ofLp) i:=actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G x gc lor sy pos i
  have eq:S=K-knActualNativeCovectorSymmetricHalf (h *ᵥ X.ofLp) Z N:=by
    ext i j
    have z:=kn_actual_the_actual_ambient_Levi_Civita_of_the_point_matched_horizontal_section_and_the_canonical_coordinate_section_have_the_signed_half_shift_cross_curl_second_form_difference_in_all_native_spatial_rows G A x gc vc e Q reg matchAt met br N np X.ofLp ν ns no sk i j
    change S i j= -(chartB G x (normChartNabla G (fun _=>eAxis j.succ) x (eAxis i.succ)) ν+chartB G x (normChartNabla G (fun _=>eAxis i.succ) x (eAxis j.succ)) ν)/2-(G x 0 i.succ*Z j+G x 0 j.succ*Z i)/(2*N) at z
    rw [V₀,V₀,ks i j,cov i,cov j] at z
    change S i j=K i j-((h *ᵥ X.ofLp) i*Z j+Z i*(h *ᵥ X.ofLp) j)/(2*N)
    rw [z];ring
  refine ⟨V,mt,vc,?_⟩
  intro J gram ori sp
  let L:=actualRecoveryNativeSpatialFrameBlock J
  have o:0<1*J.det:=by simpa only [one_mul] using ori
  have u:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J 1 o sp
  have g₃:=(kn_actual_the_genuine_horizontal_four_frame_already_makes_the_true_spatial_metric_positive_in_every_direction_with_no_extra_normalization_hypothesis G x J 1 gram o sp).1
  have skewC:(C x).transpose= -C x:=by ext i j;exact sk j.succ i.succ
  have correction:=kn_actual_a_true_orthonormal_spatial_frame_transforms_the_signed_native_Koszul_bracket_price_into_exactly_one_half_the_shift_cross_oriented_curvature_symmetric_tensor h (C x) L X.ofLp N u g₃ skewC
  change L.transpose*S*L=L.transpose*K*L-_
  rw [eq,Matrix.mul_sub,Matrix.sub_mul]
  exact congrArg (fun v:Matrix Ix3 Ix3 ℝ=>L.transpose*K*L-v) correction

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_Levi_Civita_of_the_point_matched_electrovac_representation_gives_the_pre_rigidity_corrected_second_form_of_that_same_horizontal_section_in_all_actual_orthonormal_frames_without_either_a_curvature_or_a_shape_registration
