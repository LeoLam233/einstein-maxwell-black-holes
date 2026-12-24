import TOD2_FORWARD_KN_ACTUAL_BOTH_LOCAL_MAXWELL_LAWS_FOLLOW_FROM_THE_SAME_RAW_GAUSS_WINDOW_WITH_NO_PRESCRIBED_GAP_NO_ANGULAR_GEOMETRY_AND_NO_END_M50
import TOD2_FORWARD_KN_ACTUAL_THE_HALF_EXTERIOR_OF_THE_ORIGINAL_SHIFT_IS_THE_ROTATION_OF_ITS_OWN_TRUE_SECOND_FIELD_IN_THE_ACTUAL_ORIENTED_SPATIAL_SPIN_FRAME_M52
import TOD2_FORWARD_KN_ACTUAL_THE_COVARIANT_CARTAN_SCALAR_OF_THE_GENUINE_SPATIAL_SHIFT_HAS_ZERO_DIFFERENTIAL_FROM_THE_ORIGINAL_PAIRED_FRAME_ALONE_WITHOUT_KILLING_HARMONIC_OR_MAGNETIC_INPUT_M45

/-! In a regular true rotating source chart, from one measured equality
on the same original spin frame: scalar Laplacian, signed Maxwell curl,
the actual Killing equation, and its physical half-exterior spin row. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7300000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_original_paired_source_measures_the_unchanged_rotation_half_exterior_in_its_true_spatial_triad_together_with_both_Maxwell_rows_and_full_Killing
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (t:ℝ) (q:SpaceModel):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let p:=fun y:E=> -(knActualOriginalReducedSecondPotential Er y).re
    let σ:=restTimeWrittenSlice t
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let N:=fun z=>restMassTrueGraphLapse G (σ z)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (σ z)).ofLp
    let u:=fun z:SpaceModel=>Real.log (p (σ z)+N z)
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    let b:=fun z:SpaceModel=>(V₂ (σ z)).im
    let ξ:=fun (z:SpaceModel) (i:Ix3)=>G (σ z) 0 i.succ
    let J:=actualSpinFrame (h q)
    (∀z∈Ω,knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z) →
    σ q∈Ω →
    (∀ᶠ z in 𝓝 q,(∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h z) v) ∧ p (σ z)+N z≠0) →
    actualRecoveryDensityLaplace h u q=0 ∧
      (actualRecoveryLogDifferentialAxis b=ᶠ[𝓝 q](fun z=>actualHorizontalChartDensity h z • cross3 (actualRecoveryGradient h u z) (X z))) ∧
      actualRecoveryCovectorJet h ξ q+(actualRecoveryCovectorJet h ξ q).transpose=0 ∧
      J.transpose*actualRecoveryRotationHalfExterior ξ q*J=
        b q • (horizontalCurvatureMatrix (J.transpose *ᵥ actualRecoveryLogDifferentialAxis u q):SpinRealMatrix):=by
  intro U D w W G A B p σ h N Ω₀ X u V₁ V₂ b ξ J cost hq good
  obtain ⟨lap,db,reg⟩:=kn_actual_both_original_native_Maxwell_equations_are_local_consequences_of_one_fully_measured_spacelike_window_before_either_end_is_known Ω g Er Φ F H P safe s sgn t q cost hq good
  obtain ⟨np,det,dual,gm,fm⟩:=reg.self_of_nhds
  have pos:=good.self_of_nhds.1
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have sy (y:E):(G y).transpose=G y:=actual_registered_metric_symmetry g U W P.gSymm (Real.pi/2) y
  have sym (i j:Ix3):h q i j=h q j i:=congrArg (fun Z:FourMatrix=>Z j.succ i.succ) (sy (σ q))
  have meas (y:E) (hy:y∈Ω):knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (V₂ y).im y:=
    (kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ y (cost y hy)).1
  have two:=kn_actual_the_true_Killing_exterior_in_the_original_rotating_source_is_twice_the_actual_second_potential_paired_with_the_closed_second_Maxwell_field Ω g Er Φ F H P (fun z=>(V₂ z).im) safe s sgn meas (σ q) hq
  have st:=(kn_actual_every_coefficient_of_the_true_canonical_rotating_metric_is_stationary_on_the_same_original_chart Ω g Er Φ F H P safe).2 (σ q) hq
  have K:=kn_actual_one_genuine_spin_measurement_on_the_original_section_pays_its_entire_actual_second_fundamental_form G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ t q (cost _ hq) (conn _ hq) (lor _ hq) det
  have dif (i j:Ix4):DifferentiableAt ℝ (fun z=>G z i j) (σ q):=((gs i j).contDiffAt (P.ernst.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have kill:=kn_actual_stationarity_and_the_computed_zero_second_form_make_the_full_actual_covariant_shift_jet_Killing G t q (conn _ hq) (lor _ hq) (Filter.Eventually.of_forall sy) dif pos (fun i j=>st i.succ j.succ) K
  exact ⟨lap,db,kill,kn_actual_the_native_half_shift_exterior_is_the_same_original_magnetic_potential_times_the_actual_positive_fiber_rotation_of_the_electric_covector G B t q (h q) (N q) (V₂ (σ q)).re (b q) (X q) (actualRecoveryLogDifferentialAxis u q) np sym pos det (fun i=>dif 0 i.succ) two dual gm fm⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_paired_source_measures_the_unchanged_rotation_half_exterior_in_its_true_spatial_triad_together_with_both_Maxwell_rows_and_full_Killing
