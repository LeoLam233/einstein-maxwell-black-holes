import TOD2_FORWARD_KN_ACTUAL_THE_INTRINSIC_DIVERGENCE_OF_THE_SINGLE_PAIRED_ELECTRIC_CURRENT_FROM_THE_TRUE_SECOND_MAXWELL_ON_THE_REAL_SECTION_IS_HALF_H2084317DA7_M104
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_SECOND_ELECTRIC_VECTOR_IN_THE_ORIGINAL_GAUSS_SPIN_TETRAD_IS_THE_VERY_SAME_NATIVE_DENSITIZED_IMAGINARY_TWO_FORM_HD338B0A864_M104
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_SCALAR_DIFFERENTIAL_ON_AN_ORIGINAL_CLOCK_SLICE_CONTRACTED_WITH_THE_NATIVE_CURRENT_IS_THE_IDENTICAL_SCALAR_IN_THE_GENUINE_HORIZONTAL_FOUR_TETRAD_M105
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_SECOND_MAXWELL_CONTRACTION_SUPPLIES_ALL_ORIGINAL_HORIZONTAL_DP_AND_DB_ROWS_IN_THE_PREFERRED_FUTURE_TRIAD_BEFOR_H5802B0A33F_M97
import integration_tod3.SpinActualPhysicalOrientationFrame
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_true_original_spacelike_clock_section_pays_the_literal_native_current_of_its_own_paired_electric_slot_and_the_divergences_and_magnetic_gradient_in_the_same_preferred_spin_frame_before_rigidity
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀y∈Ω,0<1+g y 0 0) (τ:ℝ) (x:SpaceModel) (hx:restTimeWrittenSlice τ x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U (fun _=>w) t
    let Z:=registeredAngleSecond U H (fun _=>w) t
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let σ:=restTimeWrittenSlice τ
    let y:=σ x
    let h:SpatialCov2:=fun q=>restMassPhysicalSpatialBlock G (σ q)
    let ρ:=actualHorizontalChartDensity h
    let E₂:=fun q=>horizontalCurvatureDensityRead (ρ q) (fun i j:Ix3=>readImagTwo Z (σ q) i.succ j.succ)
    let c:=fun q=>horizontalCurvatureDensityRead (ρ q) (C (σ q))
    let b:=fun q=>(knActualOriginalReducedSecondPotential Er (σ q)).im
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let Ef:=actualPairElectricWritten (readRealTwo Z) y J
    let Bf:=actualPairMagneticWritten G (readRealTwo Z) y J 1
    let cf:=actualRecoveryNativeCurvatureInTrueFrame (C y) J
    let X:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp
    let db:=L.transpose *ᵥ actualNativeScalarAxisDifferential b x
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) →
      L *ᵥ Ef=E₂ x ∧ L *ᵥ cf=c x ∧
      L *ᵥ (Ef-(b x/2) • cf)=E₂ x-(b x/2) • c x ∧ db=(-(restMassTrueGraphLapse G y)) • Bf-cross3 X Ef ∧
      actualHorizontalIntrinsicDivergence h E₂ x=dot3 cf db ∧ actualHorizontalIntrinsicDivergence h c x=0 ∧
      actualHorizontalIntrinsicDivergence h (fun q=>E₂ q-(b q/2) • c q) x=dot3 cf db/2:=by
  intro U t w G Z C σ y h ρ E₂ c b J L Ef Bf cf X db pos
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hx (safe y hx)
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe y hx pos
  obtain ⟨_,plus,gram,time,_,block⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G y conn lor sy pos
  have sym(i j:Ix3):h x i j=h x j i:=congrFun (congrFun sy j.succ) i.succ
  have hd:0<(h x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y conn lor sy pos).1
  have ori:0<L.det:=by
    change 0<(actualRecoveryNativeSpatialFrameBlock J).det
    rw [block];exact actual_spin_native_dual_frame_det_positive _ sym pos
  obtain ⟨_,_,za,_,zd⟩:=kn_actual_a_genuine_electrovac_room_gives_the_physical_spacetime_Hodge_and_all_alternating_rows_of_both_prescribed_horizontal_fields_before_commutator_rigidity_on_one_native_chart Ω g Er Φ F H P y hx un
  have ele:L *ᵥ Ef=E₂ x:=kn_actual_the_true_electric_vector_of_a_genuine_selfdual_second_Maxwell_field_in_the_preferred_physical_tetrad_is_exactly_the_same_native_oriented_spatial_flux_density_before_rigidity G Z y J lor plus gram time za (actual_writtenHodge_as_physicalPoint G Z y zd.1) ori
  have orth:=(kn_actual_the_genuine_horizontal_four_frame_already_makes_the_true_spatial_metric_positive_in_every_direction_with_no_extra_normalization_hypothesis G y J 1 gram (by simpa only [one_mul] using plus) time).1
  have cc:L *ᵥ cf=c x:=kn_actual_every_genuine_positive_spatial_orthonormal_frame_pushes_its_measured_curvature_back_to_the_true_same_spatial_curl_divided_by_the_actual_horizontal_metric_density (h x) (C y) J hd
    (actual_recovery_the_native_prescribed_spatial_curvature_is_skew Ω g Er Φ F H P w y hx) orth ori
  let V:=knActualOriginalReducedSecondPotential Er
  have Vval:V=(fun z=> -(1-U z)/U z):=by
    funext z
    change -(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have formula:V=(fun z=>manuscriptV₂ Er (sinAngle t) z/U z):=by
    funext z;change _/chiAngle (U z) (Real.pi/2)=_;rw [kn_sZero_actual_angle_uses_U]
  have ud:=(((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have dd:DifferentiableAt ℝ V y:=by
    rw [Vval]
    have one:DifferentiableAt ℝ (fun _:E=>(1:ℂ)) y:=differentiableAt_const _
    apply ((one.sub ud).neg.mul (ud.inv un)).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z=>show -(1-U z)/U z= -(1-U z)*(U z)⁻¹ from div_eq_mul_inv _ _)
  let deriv:=fun i:Ix3=>fderiv ℝ (fun z=>(V z).im) y (WithLp.toLp 2 (J *ᵥ frameUnit i.succ))
  obtain ⟨native,dot⟩:=kn_actual_the_genuine_signed_covector_of_any_original_spacetime_scalar_on_one_clock_slice_acts_on_the_same_physical_current_in_spatial_and_in_full_orthonormal_coordinates τ x J time (fun z=>(V z).im) (Complex.imCLM.differentiableAt.comp y dd) cf
  have nd:db=deriv:=native
  have dotId:dot3 (c x) (actualNativeScalarAxisDifferential b x)=dot3 cf db:=by
    rw [←cc,nd];exact dot
  have dbFormula:db=(-(restMassTrueGraphLapse G y)) • Bf-cross3 X Ef:=by
    rw [nd];funext i;exact (kn_actual_the_second_true_potential_in_its_original_positive_horizontal_room_has_its_two_intrinsic_three_direction_rows_dp_and_db_from_the_full_Maxwell_and_dual_in_the_preferred_spin_frame_without_any_cost_or_curl_hypothesis Ω g Er Φ F H P safe y hx pos i).2
  have beta:b=(fun q=>(manuscriptV₂ Er (sinAngle t) (σ q)/U (σ q)).im):=congrArg (fun W:E→ℂ=>fun u:SpaceModel=>(W (σ u)).im) formula
  have de:=kn_actual_the_true_electric_vector_of_the_second_original_horizontal_Maxwell_field_has_intrinsic_divergence_equal_to_the_same_curvature_applied_to_the_true_second_magnetic_potential_on_each_spacelike_native_section Ω g Er Φ F H P safe τ x hx pos
  have dc:=kn_actual_the_intrinsic_divergence_of_the_true_horizontal_curvature_on_the_original_section_is_zero_at_every_spacelike_node_of_its_genuine_canonical_Ernst_room_before_any_rigidity_or_horizontal_integrability Ω g Er Φ F H P safe τ x hx pos
  have ds:=kn_actual_the_single_paired_electric_field_in_the_true_horizontal_metric_on_each_original_raw_Ernst_room_has_its_intrinsic_divergence_determined_by_its_own_magnetic_potential_and_curvature_before_any_zero_fee Ω g Er Φ F H P safe τ x hx pos
  refine ⟨ele,cc,?_,dbFormula,?_,dc,?_⟩
  · rw [Matrix.mulVec_sub,Matrix.mulVec_smul,ele,cc]
  · rw [←dotId,beta];exact de
  · rw [←dotId,beta];exact ds
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_true_original_spacelike_clock_section_pays_the_literal_native_current_of_its_own_paired_electric_slot_and_the_divergences_and_magnetic_gradient_in_the_same_preferred_spin_frame_before_rigidity
