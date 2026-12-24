import TOD2_FORWARD_KN_ACTUAL_THE_CORRECTED_HORIZONTAL_SHAPE_IS_THE_ACTUAL_SYMMETRIC_SECOND_FORM_OF_A_GENUINE_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_H845831368D_M100
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryRicci StationaryTransform StationaryPrimitive ChartCovariance PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_given_point_matched_electrovac_primitive_of_the_genuine_normal_spatial_room_has_the_actual_original_corrected_shape_in_the_identical_physical_spin_frame
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F B)
    (safe:∀z∈Ω,0<1+g z 0 0) (V:CanonicalRotationPrimitive Ω (originalU Er) B) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U (fun _=>w) t
    let h:=restMassPhysicalSpatialBlock G x
    let ν:=restMassTrueGraphNormal G x
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U B
    let A:=registeredAngleMetric g U V.angle t
    let e:=knActualShiftedHorizontalBasis (fun z=>w z-V.angle t z)
    let Q:FourMatrix:=fun i j=>realExteriorChart w x i j-(registeredPrimitiveTheta U B 0 x i j).re
    let H:=fun i j:Ix3=>chartB A x (normChartNabla A (e j.succ) x (e i.succ x)) ν
    let S:SpinRealMatrix:=fun i j=> -(H i j+H j i)/2
    (∀u:Tangent,u≠0→0<spinPhysicalQuadratic h u) → V.angle t x=w x →
    (∀i,DifferentiableAt ℝ (e i) x) →
    (∀i j,(fun z=>chartB A z (e i z) (e j z))=ᶠ[𝓝 x](fun z=>G z i j)) →
    (∀i j,chartTrueFieldBracket (e i) (e j) x=Q i j • eAxis 0) →
    (∀i,Q i 0=0) → (∀i j,Q i j= -Q j i) →
    ∀J:FourMatrix,ηLorentzFour=J.transpose*G x*J → 0<J.det → (∀i:Ix3,J 0 i.succ=0) →
      let L:=actualRecoveryNativeSpatialFrameBlock J
      L.transpose*S*L=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J x:=by
  intro U t w G h ν C A e Q H S pos mt reg met br0 no sk
  let X:=actualRecoveryTrueProductShift G x
  let N:=restMassTrueGraphLapse G x
  have matchAt(i:Ix4):e i x=eAxis i:=by
    change eAxis i+(w x-V.angle t x) i • eAxis 0=eAxis i
    rw [mt,sub_self];simp
  have br(i j:Ix4):chartTrueFieldBracket (e i) (e j) x=Q i j • e 0 x:=by rw [matchAt];exact br0 i j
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
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_given_point_matched_electrovac_primitive_of_the_genuine_normal_spatial_room_has_the_actual_original_corrected_shape_in_the_identical_physical_spin_frame
