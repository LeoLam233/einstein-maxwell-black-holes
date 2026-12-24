import TOD2_C30R_ACTUAL_THE_TWO_REAL_SLICES_PRODUCE_ONE_GENUINE_HODGE_ORIENTED_DIRAC_METRIC_ATLAS_WITH_ITS_TRUE_GLOBAL_MAXWELL_AND_CURVATURE_CURRENTS_H798824BFFA_M117
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead
import TOD2_FORWARD_KN_ACTUAL_THE_FIRST_CHARGE_ROTATED_SPACETIME_TWO_FORM_IS_CONSTRUCTED_ON_THE_ORIGINAL_MANIFOLD_WITH_ITS_TRUE_SECOND_FIELD_AND_RAW_POTENTIAL_AND_NOT_PASSED_IN_AS_A_GAUSS_SLOT_M93
import integration_tod3.RecoveryActualOriginalSectionDeterminesTheFullTwoSidedPhysicalClockOrbitChartBeforeAnyModel
import TOD2_FORWARD_KN_ACTUAL_THE_SELECTED_PHYSICAL_DIRAC_BOOK_CAN_RETAIN_ITS_TRUE_NORMAL_TETRAD_BOTH_MARKED_MAXWELL_FIELDS_SHIFT_CURVATURE_AND_IMAGINARY_POTENTIAL_IN_ITS_OWN_ORIGINAL_ROOM_RAW_M116
import TOD2_FORWARD_KN_ACTUAL_ZERO_ELECTRIC_AND_MAGNETIC_FIRST_ROWS_OF_THE_VERY_SAME_UNREFLECTED_DIRAC_SLOT_ERASE_THE_ENTIRE_GENUINE_COMPLEX_FIRST_FI_H533903168C_M119
import TOD2_FORWARD_KN_ACTUAL_THE_MARKED_RAW_SOURCE_EQUATIONS_HOLD_FOR_THE_LITERAL_NATIVE_GAUGE_ROTATED_FARADAY_AND_ITS_OWN_ORIENTED_PHYSICAL_DUAL_IN_EVERY_GIVEN_POSITIVE_ADM_BOX_M85
import TOD2_FORWARD_KN_ACTUAL_THE_CORRECTED_COMPLEX_KILLING_FIELD_IN_EVERY_HODGE_POSITIVE_SOURCE_BOX_IS_THE_PULLBACK_OF_ONE_PAIR_OF_GENUINE_ORIGINAL_SPACETIME_TENSORS_INCLUDING_THEIR_TWIST_M91

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_single_full_rank_native_spacetime_read_of_the_complex_physical_first_field_as_zero_annihilates_its_entire_two_real_tensors_on_all_original_tangents_and_therefore_in_every_other_chart_through_the_same_event
    {M:Type*} [TopologicalSpace M] [ChartedSpace E M]
    (s:E→M) (A B:MetricField M) (y:E) (onto:Surjective (mfderiv NativeSpaceTimeModel STModel s y))
    (zero:actualRecoveryNativeOriginalComplexTensor s A B y=0):
    A (s y)=0 ∧ B (s y)=0 ∧ ∀(k:E→M)(z:E),k z=s y → actualRecoveryNativeOriginalComplexTensor k A B z=0:=by
  have tabs(i j:Ix4):
      restMassActualNativeSpacetimeTensorPull s A y i j=0 ∧ restMassActualNativeSpacetimeTensorPull s B y i j=0:=by
    have h:=congrFun (congrFun zero i) j
    exact ⟨congrArg Complex.re h,congrArg Complex.im h⟩
  have erase(C:MetricField M)(v:∀i j,restMassActualNativeSpacetimeTensorPull s C y i j=0):C (s y)=0:=by
    ext a b
    obtain ⟨u,rfl⟩:=onto a
    obtain ⟨w,rfl⟩:=onto b
    change C (s y) (mfderiv NativeSpaceTimeModel STModel s y u) (mfderiv NativeSpaceTimeModel STModel s y w)=0
    have killed (a b:E):chartB (restMassActualNativeSpacetimeTensorPull s C) y a b=0:=by
      rw [chartB_eval]
      simp only [v,zero_mul,Finset.sum_const_zero]
    exact (actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings C s y u w).symm.trans (killed u w)
  have a:=erase A (fun i j=>(tabs i j).1)
  have b:=erase B (fun i j=>(tabs i j).2)
  have a_at {p:M} (h:p=s y):A p=0 := by cases h;exact a
  have b_at {p:M} (h:p=s y):B p=0 := by cases h;exact b
  refine ⟨a,b,?_⟩
  intro k z hz
  funext i j
  apply Complex.ext
  · change A (k z) _ _=0
    rw [a_at hz]
    rfl
  · change B (k z) _ _=0
    rw [b_at hz]
    rfl
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_full_rank_native_spacetime_read_of_the_complex_physical_first_field_as_zero_annihilates_its_entire_two_real_tensors_on_all_original_tangents_and_therefore_in_every_other_chart_through_the_same_event

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
theorem kn_actual_every_true_orbit_chart_of_a_genuine_horizontal_section_has_the_original_physical_center_and_a_surjective_four_dimensional_tangent_at_its_literal_zero_clock
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (q:OrbitSpace H.flow H.outside):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun v:E=>(restMassActualProductChartRead W e D.a⁻¹ v).val
    let y:=restTimeWrittenSlice 0 (e q)
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
      s y=(σ q).val ∧ ContMDiffAt NativeSpaceTimeModel STModel ∞ s y ∧
      Surjective (mfderiv NativeSpaceTimeModel STModel s y):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e W s y ss ec ei
  have clock:actualRecoveryOriginalSectionClock H D σ (σ q).val=0:=by
    have b:actualRecoveryOriginalSectionClock H D σ (σ q).val=
        D.a*((D.product.symm (σ q)).1-(D.product.symm (σ (H.actualOrbitProjection (σ q)))).1):=
      actual_recovery_extended_DOC_read_on_its_physical_source H _ _ (σ q)
    rw [sec,sub_self,mul_zero] at b
    exact b
  have all:=actual_recovery_a_genuine_smooth_section_produces_all_four_real_coordinate_directions_at_every_original_point H D σ C (σ q)
  dsimp only at all
  rw [sec q] at all
  obtain ⟨same,yr,_,_,read,onto,_⟩:=all ss ec ei
  rw [clock] at yr
  rw [yr] at same read onto
  exact ⟨same,read,onto⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_true_orbit_chart_of_a_genuine_horizontal_section_has_the_original_physical_center_and_a_surjective_four_dimensional_tangent_at_its_literal_zero_clock

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_same_two_zero_first_electromagnetic_slots_at_a_true_original_Dirac_mark_identify_both_global_horizontal_first_tensors_as_zero_on_all_physical_tangents_at_the_section_event_and_in_any_other_native_spacetime_chart_through_it
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (q:OrbitSpace H.flow H.outside) (S₀:ActualPairSlot) (K₀:M3) (Ef X db:V3) (β:ℝ)
    (marked:KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q S₀ K₀ Ef X db β)
    (e0:S₀.E₁=0) (m0:S₀.B₁=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let Z:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
    let k:=(σ q).val
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
      (Z k).1=0 ∧ (Z k).2=0 ∧ ∀(j:E→M)(z:E),j z=k →
        actualRecoveryNativeOriginalComplexTensor j (fun v=>(Z v).1) (fun v=>(Z v).2) z=0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e Z k ss ec ei
  let α:=D.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
  let a:=fun x=>α*D.electric x
  let b:=fun x=>α*D.magnetic x
  let pt:H'.outside:=⟨k,reg.symm ▸ (σ q).property⟩
  let y:=restTimeWrittenSlice 0 (e q)
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
  obtain ⟨same,_,onto⟩:=kn_actual_every_true_orbit_chart_of_a_genuine_horizontal_section_has_the_original_physical_center_and_a_surjective_four_dimensional_tangent_at_its_literal_zero_clock H D σ sec C q ss ec ei
  change s y=k at same
  obtain ⟨N,nq,nr,ny,rot,safe,_,rows⟩:=marked
  have proper:=kn_actual_the_Hodge_positive_center_mark_of_one_genuine_orbit_atlas_transports_the_same_orientation_to_every_point_of_every_registered_original_affine_room_with_that_chart_and_physical_clock H D σ C orient q N nq nr
  have read:(fun z:E=>(N.read z).val)=s:=funext nr
  let g:=restMassActualNativeSpacetimeTensorPull s H.g
  have gy:N.metric y=g y:=by
    simpa only [read] using (kn_actual_every_given_oriented_ADM_source_box_owns_the_literal_original_rank_transform_equations_for_its_actual_phased_Faraday_Hodge_and_registered_gravitational_potential H D θ pt N proper).1 y ny
  let c:=Complex.mk (Real.cos θ) (Real.sin θ)
  let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
  let Φ:=fun z:E=>c*N.originalPhi a b z
  let U:=originalU Er
  let T:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let F:=actualRecoveryNativeOriginalComplexTensor s T (actualOrientedDual D.orientation H.g T)
  let K:=N.originalCorrected a b
  let Q:=actualRecoveryNativeOriginalComplexTensor s (knActualPhysicalCorrectedRealTwo H' o a b) (actualCorrectedTwistTwo H' o a b)
  have Ky:K y=Q y:=by
    simpa only [read] using kn_actual_every_true_Hodge_oriented_stationary_box_reads_one_actual_corrected_Killing_two_form_and_its_real_twist_on_the_very_same_original_four_tangent_columns N o proper a b y ny
  have fy:Φ y=c*knActualOriginalCoulombPotentialAt H D (s y):=by
    change c*Complex.mk (a (N.read y).val) (b (N.read y).val)=_
    rw [nr];rfl
  obtain ⟨jp,met,_,_,_,_,_,_,_,el,mg,_⟩:=rows
  obtain ⟨van,une,_⟩:=kn_actual_at_any_single_true_source_event_the_two_zero_first_Maxwell_readings_already_erase_the_whole_complex_projective_field_and_the_genuine_four_derivative_of_the_actual_charge_ratio_without_any_other_zero_defect_or_assumed_nearby_window N.dom N.metric Er Φ F K rot y ny (safe y ny) _ met jp (el.symm.trans e0) (mg.symm.trans m0)
  have proj:restActualGraphProjection y∈e.target:=by
    change restActualGraphProjection (restTimeWrittenSlice 0 (e q))∈e.target
    rw [rest_actual_graph_projection_slice]
    exact e.map_source (C.memSource q)
  have good:1+g y 0 0≠0:=by rw [←gy];exact (safe y ny).ne'
  have f1:=kn_actual_the_entire_first_native_Maxwell_field_is_the_pull_of_one_global_genuine_spacetime_form_constructed_from_its_true_angular_phase_and_the_same_transformed_second_field_before_any_bracket_or_spin_vanishes H D σ e θ y ss ei proj good une
  have erase:actualRecoveryNativeOriginalComplexTensor s (fun v=>(Z v).1) (fun v=>(Z v).2) y=0:=by
    rw [f1]
    change registeredAngleFirst U (fun z=>c*knActualOriginalCoulombPotentialAt H D (s z)) F Q (fun _=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U (Real.pi/2))) (Real.pi/2) y=0
    have gauge:actualRecoveryNativeGaugeFromOldMetric N.metric (registeredAngleD U (Real.pi/2)) y=
        actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U (Real.pi/2)) y := by
      unfold actualRecoveryNativeGaugeFromOldMetric
      rw [gy]
    change registeredAngleFirst U Φ F K (fun _=>actualRecoveryNativeGaugeFromOldMetric N.metric (registeredAngleD U (Real.pi/2))) (Real.pi/2) y=0 at van
    simpa only [registeredAngleFirst,rankScaledField,rankUnscaledField,gauge,fy,Ky] using van
  have all:=kn_actual_a_single_full_rank_native_spacetime_read_of_the_complex_physical_first_field_as_zero_annihilates_its_entire_two_real_tensors_on_all_original_tangents_and_therefore_in_every_other_chart_through_the_same_event s (fun v=>(Z v).1) (fun v=>(Z v).2) y onto erase
  rw [same] at all
  exact all
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_two_zero_first_electromagnetic_slots_at_a_true_original_Dirac_mark_identify_both_global_horizontal_first_tensors_as_zero_on_all_physical_tangents_at_the_section_event_and_in_any_other_native_spacetime_chart_through_it

