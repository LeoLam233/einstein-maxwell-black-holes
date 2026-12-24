import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_HORIZONTAL_ZERO_SPIN_MEASUREMENT_ALONE_FORCES_THE_FULL_SPATIAL_DIFFERENTIAL_OF_THE_ORIGINAL_SQUARED_ERNST_L_HFA321F8143_M89
import TOD2_FORWARD_KN_ACTUAL_ONE_PHYSICAL_HODGE_MARKED_ZERO_SPIN_COST_ON_THE_ORIGINAL_HORIZONTAL_SECTION_WITH_ITS_ADM_KILLING_CLOCK_AND_ACTUAL_COMPLEX_FIELDS_M88
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ZERO_SPIN_GAUSS_FRAME_ON_THE_HORIZONTAL_CUT_ITSELF_PAYS_POSITIVITY_OF_EVERY_SPATIAL_DIRECTION_WITHOUT_ANOTHER_SECTION_METRIC_OR_A_SEPARATE_POSITIVITY_INPUT_M88
import TOD2_FORWARD_KN_ACTUAL_BOTH_LOCAL_MAXWELL_LAWS_FOLLOW_FROM_THE_SAME_RAW_GAUSS_WINDOW_WITH_NO_PRESCRIBED_GAP_NO_ANGULAR_GEOMETRY_AND_NO_END_M50
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_same_positive_radial_branch_and_one_registered_horizontal_spin_measurement_produce_the_true_divergence_free_log_gradient_angular_cross_and_entire_second_field_at_every_native_zero_clock_point
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F Hc:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F Hc)
    (safe:∀z∈Ω,0<1+g z 0 0) (sg:ℝ) (sig:sg=1∨sg= -1) (measure:knActualZeroSpinOnTheGenuineHorizontalSlice Ω g Er Φ F Hc sg):
    let U:=originalU Er
    let W:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U (Real.pi/2))
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let B:=registeredAngleSecond U Hc W (Real.pi/2)
    let S₀:=restTimeWrittenSlice 0
    let V:=knActualOriginalReducedSecondPotential Er
    let b:=fun z:SpaceModel=>(V (S₀ z)).im
    let p:=fun z:SpaceModel=> -(V (S₀ z)).re
    let N:=fun z:SpaceModel=>restMassTrueGraphLapse G (S₀ z)
    let h:=fun z:SpaceModel=>restMassPhysicalSpatialBlock G (S₀ z)
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (S₀ z)).ofLp
    let u:=fun z:SpaceModel=>Real.log (p z+N z)
    (∀z,S₀ z∈Ω→0<p z) →
    ∀z,S₀ z∈Ω→actualRecoveryDensityLaplace h u z=0 ∧
      actualRecoveryLogDifferentialAxis b z=actualHorizontalChartDensity h z • cross3 (actualRecoveryGradient h u z) (X z) ∧
      readRealTwo B (S₀ z)=actualRecoveryStaticElectricSlots (-(N z)) (fun i=>fderiv ℝ u z (endUnitAxis i)):=by
  intro U W G B S₀ V b p N h X u pp z hz
  let A:=registeredAngleFirst U Φ F Hc W (Real.pi/2)
  let K:=actualRecoveryPrescribedNativeSpatialCurvature (W 0) U Hc
  let V₁:=fun t=>Φ t/U t
  have cut:∀q,S₀ q∈Ω→knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) K sg V₁ V (S₀ q):=measure
  have all:=kn_actual_the_genuine_original_four_dimensional_rotation_chart_and_its_one_spatial_zero_spin_measurement_give_the_full_registered_Gauss_book_everywhere_in_that_same_chart Ω g Er Φ F Hc P safe sg cut
  have neigh:∀ᶠ y in 𝓝 z,S₀ y∈Ω:=(rest_time_written_slice_hasFDerivAt 0 z).continuousAt.eventually (P.ernst.isOpen.mem_nhds hz)
  have data:=kn_actual_both_original_native_Maxwell_equations_are_local_consequences_of_one_fully_measured_spacelike_window_before_either_end_is_known Ω g Er Φ F Hc P safe sg sig 0 z all hz (neigh.mono (fun y hy=>by
    have positive:=kn_actual_the_source_zero_spin_measurement_itself_supplies_strict_three_metric_positivity_on_this_exact_original_horizontal_section G (readRealTwo A) (readRealTwo B) K sg V₁ V (S₀ y) (cut y hy)
    have npos:0<N y:=(kn_actual_the_local_equality_on_the_horizontal_section_annihilates_the_full_true_mass_gap_differential_before_fixing_its_sign_or_invoking_a_real_inner_end Ω g Er Φ F Hc P safe sg sig cut y hy).2.2.1
    exact ⟨positive,(add_pos (pp y hy) npos).ne'⟩))
  exact ⟨data.1,data.2.1.self_of_nhds,data.2.2.self_of_nhds.2.2.2.2⟩

theorem kn_actual_equality_of_two_physical_metric_and_potential_germs_on_one_open_three_room_preserves_the_exact_density_Laplace_value_at_every_point_even_when_the_two_extensions_differ_elsewhere
    (S:Set SpaceModel) (op:IsOpen S) (h k:SpatialCov2) (u v:SpaceModel→ℝ) (he:EqOn h k S) (ue:EqOn u v S) (z:SpaceModel) (hz:z∈S):
    actualRecoveryDensityLaplace h u z=actualRecoveryDensityLaplace k v z:=by
  have grad(x:SpaceModel) (hx:x∈S):actualRecoveryGradient h u x=actualRecoveryGradient k v x:=by
    have germ:u=ᶠ[𝓝 x]v:=(op.eventually_mem hx).mono (fun y hy=>ue hy)
    unfold actualRecoveryGradient
    rw [he hx,germ.fderiv_eq]
  unfold actualRecoveryDensityLaplace
  apply Finset.sum_congr rfl
  intro i _
  have flux:(fun y=>actualHorizontalChartDensity h y*actualRecoveryGradient h u y i)=ᶠ[𝓝 z](fun y=>actualHorizontalChartDensity k y*actualRecoveryGradient k v y i):=
    (op.eventually_mem hz).mono (fun y hy=>by change Real.sqrt (h y).det*actualRecoveryGradient h u y i=Real.sqrt (k y).det*actualRecoveryGradient k v y i;rw [he hy,grad y hy])
  rw [flux.fderiv_eq]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_positive_radial_branch_and_one_registered_horizontal_spin_measurement_produce_the_true_divergence_free_log_gradient_angular_cross_and_entire_second_field_at_every_native_zero_clock_point
#print axioms EMClassification.Tod3.Recovery.kn_actual_equality_of_two_physical_metric_and_potential_germs_on_one_open_three_room_preserves_the_exact_density_Laplace_value_at_every_point_even_when_the_two_extensions_differ_elsewhere
