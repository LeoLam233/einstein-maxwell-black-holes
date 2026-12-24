import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_ROTATING_SHIFT_ANNIHILATES_THE_DERIVATIVE_OF_ITS_SOURCE_ELECTRIC_CARTAN_SCALAR_FROM_ONE_NATIVE_ZERO_BUDGET_AND_NO_REGISTERED_MAGNETIC_ROW_M45
import TOD2_FORWARD_KN_ACTUAL_STATIONARY_ZERO_SECOND_FORM_OF_THE_TRUE_ORIGINAL_SECTION_FORCES_THE_PHYSICAL_MIXED_ROW_TO_BE_KILLING_IN_EVERY_NATIVE_SPATIAL_CHART_M43
import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_FULLY_MEASURED_PAIRED_FRAME_TIES_BOTH_ERNST_SCALARS_THE_GENUINE_SHIFT_AND_THE_ENTIRE_NATIVE_SECOND_FUNDAMENTAL_FORM_TO_ITS_ZERO_COST_M42
import TOD2_FORWARD_KN_ACTUAL_THE_REGULAR_ORIGINAL_ERNST_WINDOW_MAKES_ALL_COMPONENTS_OF_ITS_CANONICAL_NATIVE_RANK_METRIC_STATIONARY_WITHOUT_A_NEW_KILLING_HYPOTHESIS_M43

/-! Do not assume a Killing shift, separate harmonic equation, or
magnetic Cartan row. One adapted-frame defect, evaluated with both
actual Ernst potentials, actual K and X, pays all three. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7100000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_measured_rotating_source_frame_forces_the_Cartan_scalar_of_the_true_shift_to_have_zero_derivative_without_any_separate_PDE_or_Killing_equation
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (t d:ℝ) (q:SpaceModel):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let p:=fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re
    let σ:=restTimeWrittenSlice t
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let N:=fun z=>restMassTrueGraphLapse G (σ z)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (σ z)).ofLp
    let u:=fun z:SpaceModel=>Real.log (p (σ z)+N z)
    let S:=σ ⁻¹' Ω
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    (∀z∈Ω,knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z) →
    σ q∈Ω →
    (∀z∈S,(∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h z) v) ∧ 0<p (σ z)+N z ∧
      (p (σ z))^2-(N z)^2=d^2) →
    HasFDerivAt (actualRecoveryAxialElectricRead u X) (0:SpaceModel→L[ℝ]ℝ) q := by
  intro U D w W G A B p σ h N Ω₀ X u S V₁ V₂ cost hq old
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have sy (y:E):(G y).transpose=G y:=actual_registered_metric_symmetry g U W P.gSymm (Real.pi/2) y
  have hd:0<(h q).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G (σ q) (conn _ hq) (lor _ hq) (sy _) (old q hq).1).1
  have still:= (kn_actual_every_coefficient_of_the_true_canonical_rotating_metric_is_stationary_on_the_same_original_chart Ω g Er Φ F H P safe).2 (σ q) hq
  have K:=kn_actual_one_genuine_spin_measurement_on_the_original_section_pays_its_entire_actual_second_fundamental_form G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ t q (cost _ hq) (conn _ hq) (lor _ hq) hd
  have kill:=kn_actual_stationarity_and_the_computed_zero_second_form_make_the_full_actual_covariant_shift_jet_Killing G t q (conn _ hq) (lor _ hq) (Filter.Eventually.of_forall sy)
    (fun a b=>((gs a b).contDiffAt (P.ernst.isOpen.mem_nhds hq)).differentiableAt (by simp)) (old q hq).1 (fun i j=>still i.succ j.succ) K
  exact kn_actual_the_true_native_axial_Maxwell_scalar_has_zero_derivative_from_the_same_original_Gauss_cost_without_a_separate_harmonic_or_magnetic_premise Ω g Er Φ F H P (fun z=>(V₂ z).im) safe s sgn t d q
    (fun z hz=>(kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z (cost z hz)).1) hq old kill

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_measured_rotating_source_frame_forces_the_Cartan_scalar_of_the_true_shift_to_have_zero_derivative_without_any_separate_PDE_or_Killing_equation
