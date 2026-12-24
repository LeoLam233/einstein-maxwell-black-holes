import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_HORIZONTAL_ZERO_SPIN_MEASUREMENT_ALONE_FORCES_THE_FULL_SPATIAL_DIFFERENTIAL_OF_THE_ORIGINAL_SQUARED_ERNST_L_HFA321F8143_M89
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SINGLE_PHYSICAL_SECTION_HAS_THE_SAME_TRUE_LAPSE_AND_SCALAR_LOG_IN_EACH_GENUINE_SPACETIME_ADAPTED_ROOM_BEFORE_CHOOSING_THE_MODEL_M64
import TOD2_FORWARD_KN_ACTUAL_EVERY_ORBIT_CHART_REGISTERS_ALL_TEN_ENTRIES_OF_THE_SAME_GLOBAL_TRANSFORMED_METRIC_AND_ITS_SAME_PHYSICAL_SECTION_AND_KILLING_COVECTOR_ON_THE_WHOLE_OPEN_ROOM_M85
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5650000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_two_genuine_global_orbit_scalars_coincide_throughout_every_adapted_physical_room_with_its_calculated_lapse_and_radial_potential_and_their_mass_gap_has_zero_total_differential_there
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (q:OrbitSpace H.flow H.outside)
    (Ω:Set E) (g:Cov2) (Φ:E→ℂ) (F Hc:E→Two) (sg:ℝ) (sign:sg=1∨sg= -1):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun y:E=>(restMassActualProductChartRead W e D.a⁻¹ y).val
    let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
    let U:=originalU Er
    let δ:=registeredAngleD U (Real.pi/2)
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g δ
    let G:=registeredAngleMetric g U w (Real.pi/2)
    let T:=fun x=>D.a⁻¹ • H.T x
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let κ:=fun a=>(σ a).val
    let N:=knActualIntrinsicGraphLapse C κ met T
    let p:=knActualPhysicalOriginalRadialPotential H D
    let S₀:=restTimeWrittenSlice 0
    let A:=registeredAngleFirst U Φ F Hc w (Real.pi/2)
    let B:=registeredAngleSecond U Hc w (Real.pi/2)
    let K:=actualRecoveryPrescribedNativeSpatialCurvature (w 0) U Hc
    let v₁:=fun z=>Φ z/U z
    let v₂:=knActualOriginalReducedSecondPotential Er
    ContMDiff CutModel STModel ∞ σ →
    (∀a,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart a).symm (C.chart a).target) →
    (∀a x,C.metric a x=knActualOriginalSectionIntrinsicMetric C κ met a x) →
    ActualOriginalRotationChart Ω g Er Φ F Hc → (∀z∈Ω,0<1+g z 0 0) →
    Ω⊆restActualGraphProjection ⁻¹' e.target →
    (∀z∈Ω,restMassActualNativeSpacetimeTensorPull s met z=G z) →
    (∀x,S₀ x∈Ω→knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) K sg v₁ v₂ (S₀ x)) →
    ∀x,S₀ x∈Ω→
      N (e.symm x)=restMassTrueGraphLapse G (S₀ x) ∧ p (e.symm x)= -(v₂ (S₀ x)).re ∧
      0<N (e.symm x) ∧ HasFDerivAt ((fun b=>p b^2-N b^2) ∘ e.symm) (0:SpaceModel→L[ℝ]ℝ) x:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e W s Er U δ w G T met κ N p S₀ A B K v₁ v₂ ss ei trueMetric P safe inc rank cost
  let V:=S₀ ⁻¹' Ω
  have vo:IsOpen V:=P.ernst.isOpen.preimage (continuous_iff_continuousAt.mpr (fun u=>(rest_time_written_slice_hasFDerivAt 0 u).continuousAt))
  have target (z:SpaceModel) (hz:z∈V):z∈e.target:=by
    have t:=inc hz
    change restActualGraphProjection (restTimeWrittenSlice 0 z)∈e.target at t
    rwa [rest_actual_graph_projection_slice] at t
  have smooth(a) (y:SpaceModel) (hy:y∈(C.chart a).target):MDifferentiableAt NativeSpaceModel STModel (κ∘(C.chart a).symm) y:=
    (((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss).comp_contMDiffOn (ei a)).contMDiffAt ((C.chart a).open_target.mem_nhds hy) |>.mdifferentiableAt (by simp)
  have xy(z:SpaceModel) (hz:z∈V):s (S₀ z)=κ (e.symm z):=by
    obtain ⟨sc,_,_⟩:=kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e (S₀ z) ss (ei q) (inc hz)
    exact (kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e z (sc.mdifferentiableAt (by simp))).1
  obtain ⟨_,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F Hc P safe
  have pri(z:SpaceModel) (hz:z∈V):N (e.symm z)=restMassTrueGraphLapse G (S₀ z) ∧ p (e.symm z)= -(v₂ (S₀ z)).re:=by
    let b:=e.symm z
    let y:=S₀ z
    have bz:b∈e.source:=e.map_target (target z hz)
    have addr:e b=z:=e.right_inv (target z hz)
    obtain ⟨sc,_,_⟩:=kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss (ei q) (inc hz)
    have sd:=sc.mdifferentiableAt (by simp)
    have time:T (s y)=mfderiv NativeSpaceTimeModel STModel s y (eAxis 0):=
      (kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e y sd).symm
    have germ:(κ∘e.symm)=ᶠ[𝓝 z](s∘S₀):=(vo.eventually_mem hz).mono (fun v hv=>(xy v hv).symm)
    have slots(i j:Ix4):G y i j=met (s y) (mfderiv NativeSpaceTimeModel STModel s y (eAxis i)) (mfderiv NativeSpaceTimeModel STModel s y (eAxis j)):=
      congrArg (fun m:FourMatrix=>m i j) (rank y hz).symm
    have matchg:=kn_actual_a_single_genuine_adapted_original_spacetime_chart_and_the_real_clock_generator_pay_all_six_spatial_and_all_three_mixed_atlas_slots C κ met T q z s 0 G germ sd time slots
    have pos:=kn_actual_the_source_zero_spin_measurement_itself_supplies_strict_three_metric_positivity_on_this_exact_original_horizontal_section G (readRealTwo A) (readRealTwo B) K sg v₁ v₂ y (cost z hz)
    have hv:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q z) v:=by rw [trueMetric,matchg.1];exact pos
    have bil:=(kn_actual_one_original_spacetime_graph_and_its_stationary_curvature_calibrate_the_native_lapse_and_log_of_the_same_potential_on_every_adapted_chart C κ met T (fun _=>0) smooth b q bz s 0 G)
    rw [show (C.chart q) b=z from addr] at bil
    have sy:=(actual_registered_metric_symmetry g U w P.gSymm (Real.pi/2) y)
    refine ⟨(bil germ sd time slots (trueMetric q z) (conn y hz) (lor y hz) sy hv).1,?_⟩
    have eq:=kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D (σ b)
    rw [sec b] at eq
    change p b= -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (s y))).re
    rw [show s y=κ b from xy z hz];exact eq
  intro z hz
  have out:=kn_actual_the_local_equality_on_the_horizontal_section_annihilates_the_full_true_mass_gap_differential_before_fixing_its_sign_or_invoking_a_real_inner_end Ω g Er Φ F Hc P safe sg sign cost z hz
  have rd:=pri z hz
  have same:((fun b=>p b^2-N b^2) ∘ e.symm)=ᶠ[𝓝 z](fun x=>(-(v₂ (S₀ x)).re)^2-(restMassTrueGraphLapse G (S₀ x))^2):=(vo.eventually_mem hz).mono (fun a ha=>by change p (e.symm a)^2-N (e.symm a)^2=_;rw [(pri a ha).1,(pri a ha).2])
  exact ⟨rd.1,rd.2,rd.1.symm ▸ out.2.2.1,out.2.2.2.congr_of_eventuallyEq same⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_two_genuine_global_orbit_scalars_coincide_throughout_every_adapted_physical_room_with_its_calculated_lapse_and_radial_potential_and_their_mass_gap_has_zero_total_differential_there
