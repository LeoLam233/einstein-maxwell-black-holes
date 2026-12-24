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

theorem kn_actual_a_single_pointwise_balance_gives_both_derivatives_of_the_original_logarithm_before_selecting_any_squared_gap
    (p N:E→ℝ) (y v:E) (pd:DifferentiableAt ℝ p y) (nd:DifferentiableAt ℝ N y)
    (nz:p y+N y≠0) (eq:N y*fderiv ℝ N y v=p y*fderiv ℝ p y v):
    let u:=fun z=>Real.log (p z+N z)
    fderiv ℝ p y v=N y*fderiv ℝ u y v ∧ fderiv ℝ N y v=p y*fderiv ℝ u y v:=by
  intro u
  have d:HasFDerivAt u ((p y+N y)⁻¹ • (fderiv ℝ p y+fderiv ℝ N y)) y:=(pd.hasFDerivAt.add nd.hasFDerivAt).log nz
  rw [d.fderiv]
  change fderiv ℝ p y v=N y*((p y+N y)⁻¹*(fderiv ℝ p y v+fderiv ℝ N y v)) ∧
    fderiv ℝ N y v=p y*((p y+N y)⁻¹*(fderiv ℝ p y v+fderiv ℝ N y v))
  constructor <;> field_simp [nz] <;> linarith only [eq]

theorem kn_actual_the_genuine_fully_measured_chart_pays_both_scalar_log_gradients_on_each_spacelike_native_window_before_any_global_mass_gap_or_inner_end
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
    DifferentiableAt ℝ u y ∧ ∀i:Ix3,
      chartPartial p y i.succ=N y*chartPartial u y i.succ ∧
      chartPartial N y i.succ=p y*chartPartial u y i.succ:=by
  intro U D w W G A B Ω₀ V₁ V₂ p N u cost pos nz
  have raw (z:E) (hz:z∈Ω):knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (V₂ z).im z:=
    (kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z (cost z hz)).1
  obtain ⟨ws,wt,wc,_⟩:=kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows Ω g Er Φ F H P (fun z=>(V₂ z).im) safe s sgn raw
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hy (safe y hy)
  obtain ⟨pd,_,_⟩:=kn_actual_the_negative_real_and_signed_imaginary_gradients_of_the_reduced_source_potential_are_the_two_genuine_time_contractions Ω g Er Φ F H P w ws (fun z _=>wt z) wc y hy un
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have sy:(G y).transpose=G y:=actual_registered_metric_symmetry g U W P.gSymm (Real.pi/2) y
  have hd:0<(restMassPhysicalSpatialBlock G y).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y (conn y hy) (lor y hy) sy pos).1
  obtain ⟨_,nn,_,_,_⟩:=kn_actual_a_single_original_positive_spatial_minor_gives_a_true_ambient_regular_lapse_and_fully_lowered_unit_normal_germ G Ω P.ernst.isOpen gs lor conn y hy hd
  have nd:DifferentiableAt ℝ N y:=nn.differentiableAt (by simp)
  have pp:DifferentiableAt ℝ p y:=pd
  refine ⟨(pp.add nd).log nz,?_⟩
  intro i
  have eq:=kn_actual_on_any_regular_spacelike_original_rotating_section_the_real_single_spin_cost_forces_N_times_dN_to_equal_p_times_dp_before_fixing_its_constant_or_sign Ω g Er Φ F H P safe s sgn y hy cost pos i
  exact kn_actual_a_single_pointwise_balance_gives_both_derivatives_of_the_original_logarithm_before_selecting_any_squared_gap p N y (eAxis i.succ) pp nd nz eq

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_fully_measured_chart_pays_both_scalar_log_gradients_on_each_spacelike_native_window_before_any_global_mass_gap_or_inner_end
