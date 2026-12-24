import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ORIGINAL_FOUR_METRIC_IN_EVERY_TRUE_GAUSS_WINDOW_RAISES_THE_MEASURED_RADIAL_MAXWELL_COVECTOR_WITHOUT_ANY_END_MODEL_OR_AXIS_REGISTRATION_M75
import TOD2_FORWARD_KN_ACTUAL_THE_ONE_MEASURED_ROTATING_GAUSS_FRAME_ALONE_IDENTIFIES_THE_TRUE_ELECTRIC_AND_LAPSE_GRADIENTS_WITH_THE_LOCAL_LOGARITHM_BEFORE_ANY_END_OR_GLOBAL_MASS_GAP_M49
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_ROTATING_ZERO_BUDGET_FORCES_THE_MASS_GAP_DIFFERENTIAL_N_DN_EQUALS_P_DP_WITHOUT_ANY_LAPSE_OR_ELECTRIC_REGISTRATION_ON_THE_ORIGINAL_SECTION_M48
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_REAL_SOURCE_GRADIENTS_OF_THE_SAME_REDUCED_SECOND_ER_NST_POTENTIAL_ARE_THE_TIME_ROWS_OF_THE_TRUE_FIELD_AND_ITS_ORIENTED_HODGE_M42

/-! Before selecting a global mass gap or using either physical end,
the genuine K=0 and E-M calculation already determines the local
electric logarithm, in both lapse and charge rows. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6100000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_genuine_original_spacetime_metric_raises_the_actual_four_derivatives_of_its_same_real_ernst_potential_to_the_signed_ADM_square_in_every_measured_Gauss_room
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (y:E) (hy:y∈Ω):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    let p:=fun z=> -(V₂ z).re
    let N:=restMassTrueGraphLapse G
    let u:=fun z=>Real.log (p z+N z)
    (∀z∈Ω,knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z) →
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v) →
    p y+N y≠0 →
    let h:=restMassPhysicalSpatialBlock G y
    let X:=(actualRecoveryTrueProductShift G y).ofLp
    let e:=fun i:Ix3=>chartPartial u y i.succ
    let k:=∑i:Ix3,e i*X i
    let Bsq:=∑i:Ix3,∑j:Ix3,h⁻¹ i j*(e i*e j)
    DifferentiableAt ℝ p y ∧ 0<D y ∧ frameTwoEval (g y)⁻¹ (chartPartial p y) (chartPartial p y)=D y*((N y)^2*Bsq-k^2):=by
  intro U D w W G A B Ω₀ V₁ V₂ p N u cost pos nz h X e k Bsq
  have raw (z:E) (hz:z∈Ω):knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (V₂ z).im z:=
    (kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z (cost z hz)).1
  obtain ⟨ws,wt,wc,_⟩:=kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows Ω g Er Φ F H P (fun z=>(V₂ z).im) safe s sgn raw
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hy (safe y hy)
  obtain ⟨pd,_,rows⟩:=kn_actual_the_negative_real_and_signed_imaginary_gradients_of_the_reduced_source_potential_are_the_two_genuine_time_contractions Ω g Er Φ F H P w ws (fun z _=>wt z) wc y hy un
  have bs:skew (B y):=(actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F H P w ws (fun z _=>wt z) wc y hy un).2.2.2.2
  have zero:(B y 0 0).re=0:=by
    have z:=congrArg Complex.re (bs 0 0)
    simp only [Complex.neg_re] at z
    linarith
  have grow:=kn_actual_the_genuine_fully_measured_chart_pays_both_scalar_log_gradients_on_each_spacelike_native_window_before_any_global_mass_gap_or_inner_end Ω g Er Φ F H P safe s sgn y hy cost pos nz
  have r:chartPartial p y=knActualBasicRadialCovector (N y • e):=by
    funext i
    refine Fin.cases ?_ (fun i=>(grow.2 i).1) i
    have eq: (B y 0 0).re= -chartPartial p y 0:=(rows 0).1
    change chartPartial p y 0=0
    linarith only [zero,eq]
  have exactNorm:=kn_actual_the_same_genuine_old_metric_raises_each_measured_basic_radial_cotangent_to_D_times_its_ADM_energy_minus_its_axial_square_before_picking_any_horizon Ω g Er Φ F H P safe y hy e pos
  refine ⟨pd,exactNorm.1,?_⟩
  rw [r]
  exact exactNorm.2

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_original_spacetime_metric_raises_the_actual_four_derivatives_of_its_same_real_ernst_potential_to_the_signed_ADM_square_in_every_measured_Gauss_room
