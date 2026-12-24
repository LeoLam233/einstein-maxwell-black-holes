import TOD2_FORWARD_KN_ACTUAL_THE_NONINTEGRABLE_FRAME_PULLBACK_OF_A_GENUINELY_CLOSED_SPACETIME_MAXWELL_TWO_FORM_HAS_THE_EXACT_HORIZONTAL_VOLUME_SOURCE_CURL_TIMES_ITS_SAME_ORIGINAL_TIME_CONTRACTION_M96
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_FULL_NATIVE_ROTATED_FIELDS_SATISFY_THE_ORIGINAL_PHYSICAL_FARADAY_LINEAR_COMBINATION_ON_EVERY_FOUR_TANGENT_COLUMNS_WITHOUT_ZERO_SPIN_OR_NONZERO_CHARGE_M92
import integration_tod3.RecoveryActualZeroHorizontalCurvatureDeterminesTheFullNativeCanonicalPrimitiveCurlFromTheOriginalErnstFields
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_SECOND_MAXWELL_AND_ITS_ACTUAL_DUAL_ON_THE_ORIGINAL_NONINTEGRABLE_SECTION_ARE_THE_NATIVE_SHEAR_PULLS_OF_THE_H7DC34ADFFB_M94
import TOD2_FORWARD_KN_ACTUAL_THE_MOVING_FRAME_OF_THE_TRUE_LOCAL_ELECTROVAC_REPRESENTATIVE_HAS_VERTICAL_COMMUTATOR_EXACTLY_THE_NATIVE_CANONICAL_CURVA_HA2CF3A721A_M96
import TOD2_FORWARD_KN_ACTUAL_EVERY_PRESCRIBED_CANONICAL_HORIZONTAL_EVENT_HAS_BOTH_EXACT_WRITTEN_HODGES_AND_ALTERNATING_FIELDS_FROM_ITS_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_WITHOUT_A_GLOBAL_PRIMITIVE_M92
namespace EMClassification.Tod3.Recovery
open Tod4 Set Filter StationaryTransform StationaryRicci StationaryRotation KNConverse StationaryPrimitive
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "E" => SpaceTimeModel

theorem kn_actual_every_genuine_integrated_primitive_owns_smooth_readings_for_its_full_original_complex_second_field_on_its_actual_regular_Ernst_room
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F B)
    (safe:∀y∈Ω,0<1+g y 0 0) (V:CanonicalRotationPrimitive Ω (originalU Er) B):
    let U:=originalU Er
    let t:=Real.pi/2
    let W:=V.angle
    ∀i j,ContDiffOn ℝ ∞ (fun z=>registeredAngleSecond U B W t z i j) Ω:=by
  intro U t W i j z hz
  let D:=registeredAngleD U t
  let w:=V.angle t
  have un(y:E) (hy:y∈Ω):U y≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F B P y hy (safe y hy)
  have us:ContDiffAt ℝ ∞ U z:=((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) z hz).contDiffAt (P.ernst.isOpen.mem_nhds hz)
  have ds:ContDiffAt ℝ ∞ D z:=by
    have eq:D=fun y=>Complex.normSq (registeredPrimitiveChi U 0 y):=actual_recovery_the_registered_zero_angle_metric_scale_is_the_original_real_primitive_scale U
    rw [eq]
    exact (actual_registered_theta_smooth U B 0 z ∞ us (fun a b=>(P.ernst.Hsmooth a b z hz).contDiffAt (P.ernst.isOpen.mem_nhds hz)) 0 0).2
  have dn:D z≠0:=by change Complex.normSq (chiAngle (U z) t)≠0;rw [kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr (un z hz)).ne'
  have ws(i:Ix4):ContDiffAt ℝ ∞ (fun y=>w y i) z:=by
    change ContDiffAt ℝ ∞ (fun y=>realThetaBlendZero (Real.cos t)*V.zero y i+realThetaBlendHalf (Real.cos t)*V.half y i) z
    have cs:ContDiffOn ℝ ∞ (fun y=>realThetaBlendZero (Real.cos t)*V.zero y i+realThetaBlendHalf (Real.cos t)*V.half y i) Ω:=(contDiffOn_const.mul (V.zeroSmooth i)).add (contDiffOn_const.mul (V.halfSmooth i))
    exact (cs z hz).contDiffAt (P.ernst.isOpen.mem_nhds hz)
  let A:=fun y=>actualRankA stationTime (w y) (D y)
  let a:=fun y=> -(star (U y)/(2*U y))
  have uc:ContDiffAt ℝ ∞ (fun y=>star (U y)) z:=Complex.conjCLE.contDiff.contDiffAt.comp z us
  have const:ContDiffAt ℝ ∞ (fun _:E=>(2:ℂ)) z:=contDiffAt_const
  have um:ContDiffAt ℝ ∞ (fun y=>(2:ℂ)*U y) z:=const.mul us
  have im:ContDiffAt ℝ ∞ (fun y=>((2:ℂ)*U y)⁻¹) z:=um.inv (mul_ne_zero (by norm_num : (2:ℂ)≠0) (un z hz))
  have aq:ContDiffAt ℝ ∞ (fun y=>star (U y)/((2:ℂ)*U y)) z:=by simpa only [div_eq_mul_inv] using uc.mul im
  have aa:ContDiffAt ℝ ∞ a z:=aq.neg
  have ac(k l:Ix4):ContDiffAt ℝ ∞ (fun y=>(A y k l:ℂ)) z:=by
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp z
    change ContDiffAt ℝ ∞ (fun y=>(1:FourMatrix) k l+rankTerm stationTime (fun i=>w y i/D y) k l) z
    simp only [rankTerm_slot]
    exact contDiffAt_const.add (contDiffAt_const.mul ((ws l).div ds dn))
  have bs(k l:Ix4):ContDiffAt ℝ ∞ (fun y=>B y k l) z:=(P.ernst.Hsmooth k l z hz).contDiffAt (P.ernst.isOpen.mem_nhds hz)
  have sum:ContDiffAt ℝ ∞ (fun y=>a y*(∑k:Ix4,∑l:Ix4,(A y k i:ℂ)*(A y l j:ℂ)*B y k l)) z:=
    aa.mul (ContDiffAt.sum (fun k _=>ContDiffAt.sum (fun l _=>((ac k i).mul (ac l j)).mul (bs k l))))
  have here:∀ᶠ y in 𝓝 z,y∈Ω:=P.ernst.isOpen.mem_nhds hz
  apply ContDiffAt.contDiffWithinAt
  apply sum.congr_of_eventuallyEq
  filter_upwards [here] with y hy
  exact congrFun (congrFun (kn_actual_the_literal_second_registered_complex_field_at_the_horizontal_parameter_is_one_true_rank_pull_of_the_unrotated_gravitational_two_form_with_the_unique_Ernst_coefficient U B W y (un y hy)) i) j


theorem kn_actual_the_real_dual_part_of_the_original_second_transformed_field_has_the_exact_horizontal_Maxwell_source_from_the_same_true_curvature_and_its_own_time_column_at_every_regular_point
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F B)
    (safe:∀y∈Ω,0<1+g y 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let Z:=registeredAngleSecond U B (fun _=>w) t
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U B x
    ∀i j k:Ix3,exteriorDerivative (readImagTwo Z) x i.succ j.succ k.succ=
      C i j*readImagTwo Z x 0 k.succ+C j k*readImagTwo Z x 0 i.succ+C k i*readImagTwo Z x 0 j.succ:=by
  intro U t w Z C
  let Q:FourMatrix:=fun i j=>realExteriorChart w x i j-(registeredPrimitiveTheta U B 0 x i j).re
  have un(y:E) (hy:y∈Ω):U y≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F B P y hy (safe y hy)
  obtain ⟨V,_,reg,fr,_,br,_,_⟩:=kn_actual_every_original_room_supplies_a_single_genuine_electrovac_primitive_whose_point_matched_moving_frame_has_the_full_canonical_metric_germ_and_its_true_vertical_bracket_is_the_measured_spatial_curvature_with_all_time_rows_zero Ω g Er Φ F B P (fun y hy=>(safe y hy).ne') x hx (un x hx)
  let b:=fun z=>w z-V.angle t z
  let A:=registeredAngleSecond U B V.angle t
  let H:=readImagTwo A
  have pull(i j:Ix4):(fun z=>chartB H z (knActualShiftedHorizontalBasis b i z) (knActualShiftedHorizontalBasis b j z))=ᶠ[𝓝 x](fun z=>readImagTwo Z z i j):=by
    have here:∀ᶠ y in 𝓝 x,y∈Ω:=P.ernst.isOpen.mem_nhds hx
    filter_upwards [here] with y hy
    have g:=(kn_actual_both_real_and_imaginary_parts_of_the_same_second_EM_two_form_on_the_unintegrated_native_section_are_the_actual_shear_pulls_from_any_genuine_canonical_rotation_primitive_at_every_regular_event Ω g Er Φ F B P V y hy (un y hy)).2
    have matrixRead:=kn_actual_one_pointwise_vertical_shear_frame_reads_the_whole_affine_tensor_congruence_in_its_four_actual_basis_vectors_for_an_arbitrary_bilinear_two_tensor H b y i j
    exact matrixRead.trans (congrArg (fun v:FourMatrix=>v i j) g.symm)
  have ch:chiAngle (U x) t≠0:=(kn_sZero_actual_angle_uses_U _).symm ▸ un x hx
  have data:=(actual_canonical_Maxwell_read_at Ω g Er Φ F B P V t x hx ch).2
  have cs:=kn_actual_every_genuine_integrated_primitive_owns_smooth_readings_for_its_full_original_complex_second_field_on_its_actual_regular_Ernst_room Ω g Er Φ F B P safe V
  have hH:∀i j,ContDiffOn ℝ ∞ (fun y=>H y i j) Ω:=fun i j=>Complex.imCLM.contDiff.comp_contDiffOn (cs i j)
  have hB:DifferentiableAt ℝ (chartB H) x:=(((actual_chartMetricCLM_smooth H Ω hH) x hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have skC:=(actual_registered_angle_alternating U Φ F B V.angle t x (P.Fskew x hx) (P.ernst.Hskew x hx)).2
  have sk(i j:Ix4):H x i j= -H x j i:=by simpa only [H,readImagTwo,Complex.neg_im] using congrArg Complex.im (skC i j)
  have skew(u v:E):chartB H x u v= -chartB H x v u:=by
    rw [chartB_eval,chartB_eval,Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    rw [sk j i];ring
  have close:∀i j k,exteriorDerivative H x i j k=0:=(actual_complex_closed_gives_real_pair A x data.1 data.2.1).2
  have tr(j:Ix4):H x 0 j=readImagTwo Z x 0 j:=by
    have p:=(pull 0 j).self_of_nhds
    change chartB H x (knActualShiftedHorizontalBasis b 0 x) (knActualShiftedHorizontalBasis b j x)=_ at p
    rw [fr,fr,chartB_axes] at p;exact p
  intro i j k
  have eq:=kn_actual_the_spatial_exterior_derivative_of_the_actual_nonintegrable_horizontal_read_of_one_closed_physical_spacetime_two_form_has_exactly_the_three_vertical_curvature_times_time_contraction_terms H (readImagTwo Z) b x Q reg fr br pull hB skew close i.succ j.succ k.succ
  rw [tr,tr,tr] at eq;exact eq

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_real_dual_part_of_the_original_second_transformed_field_has_the_exact_horizontal_Maxwell_source_from_the_same_true_curvature_and_its_own_time_column_at_every_regular_point
