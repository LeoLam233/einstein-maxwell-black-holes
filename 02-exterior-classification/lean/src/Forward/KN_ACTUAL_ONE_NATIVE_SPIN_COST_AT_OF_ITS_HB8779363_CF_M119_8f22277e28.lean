import TOD2_FORWARD_KN_ACTUAL_THE_SELECTED_PHYSICAL_DIRAC_BOOK_CAN_RETAIN_ITS_TRUE_NORMAL_TETRAD_BOTH_MARKED_MAXWELL_FIELDS_SHIFT_CURVATURE_AND_IMAGINARY_POTENTIAL_IN_ITS_OWN_ORIGINAL_ROOM_RAW_M116
import TOD2_FORWARD_KN_ACTUAL_ZERO_ELECTRIC_AND_MAGNETIC_FIRST_ROWS_OF_THE_VERY_SAME_UNREFLECTED_DIRAC_SLOT_ERASE_THE_ENTIRE_GENUINE_COMPLEX_FIRST_FI_H533903168C_M119
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACETIME_RATIO_AND_ITS_NATIVE_HODGE_SOURCE_BOX_HAVE_THE_IDENTICAL_ZERO_SECTION_DERIVATIVE_INCLUDING_THE_TRUE_ELECTRIC_MAGNETIC_CLOCK_AND_ALL_SPATIAL_MARKINGS_M91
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

theorem kn_actual_the_two_zero_first_field_slots_of_the_one_global_Dirac_booking_at_an_arbitrary_original_orbit_already_make_the_original_marked_charge_ratio_derivative_zero_in_its_own_center_chart_without_any_other_source_measurement
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (θ:ℝ) (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (q:OrbitSpace H.flow H.outside)
    (S₀:ActualPairSlot) (K₀:M3) (Ef X db:V3) (β:ℝ)
    (marked:KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q S₀ K₀ Ef X db β)
    (e0:S₀.E₁=0) (m0:S₀.B₁=0):
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let O:=fun v=>knActualOriginalChargeRatioAt H D c (D.product (0,v)).val
    HasFDerivAt (O ∘ (C.chart q).symm) (0:SpaceModel→L[ℝ]ℂ) (C.chart q q):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro c O
  let α:=D.a⁻¹
  let e:=C.chart q
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
  let Z:=knActualOriginalChargeRatioAt H D c
  let y:=restTimeWrittenSlice 0 (e q)
  obtain ⟨P,_,read,center,rot,safe,_,marks⟩:=marked
  let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
  let Φ:=fun z:E=>c*P.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
  let U:=originalU Er
  let F₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let F:=actualRecoveryNativeOriginalComplexTensor s F₀ (actualOrientedDual D.orientation H.g F₀)
  let K:=P.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
  obtain ⟨jp,met,_,_,_,_,_,_,_,el,mg,_⟩:=marks
  have full:HasFDerivAt (fun v=>Φ v/U v) (0:E→L[ℝ]ℂ) y:=
    (kn_actual_at_any_single_true_source_event_the_two_zero_first_Maxwell_readings_already_erase_the_whole_complex_projective_field_and_the_genuine_four_derivative_of_the_actual_charge_ratio_without_any_other_zero_defect_or_assumed_nearby_window P.dom P.metric Er Φ F K rot y center (safe y center) _ met jp (el.symm.trans e0) (mg.symm.trans m0)).2.2
  have proj(b:OrbitSpace H.flow H.outside):(D.product.symm (σ b)).2=b:=by
    have h:=D.orbit (D.product.symm (σ b)).1 (D.product.symm (σ b)).2
    rw [Prod.mk.eta,D.product.apply_symm_apply,sec] at h;exact h.symm
  have secRead(x:SpaceModel):s (restTimeWrittenSlice 0 x)=(σ (e.symm x)).val:=by
    let b:=e.symm x
    have old:D.product ((D.product.symm (σ b)).1,b)=σ b:=by
      calc
        _=D.product ((D.product.symm (σ b)).1,(D.product.symm (σ b)).2):=congrArg (fun u=>D.product ((D.product.symm (σ b)).1,u)) (proj b).symm
        _=σ b:=by rw [Prod.mk.eta,D.product.apply_symm_apply]
    exact congrArg Subtype.val ((rest_mass_actual_graph_global_product_true_thin_section D.product (fun a=>(D.product.symm (σ a)).1) e α x).trans old)
  have xy:(O∘e.symm)=(fun v=>Φ v/U v)∘restTimeWrittenSlice 0:=by
    funext x
    have h:=kn_actual_the_same_phased_original_charge_ratio_at_any_event_is_its_zero_clock_value_over_the_actual_orbit H D c (σ (e.symm x))
    rw [sec] at h
    change O (e.symm x)=c*Complex.mk (α*D.electric (P.read (restTimeWrittenSlice 0 x)).val) (α*D.magnetic (P.read (restTimeWrittenSlice 0 x)).val)/U (restTimeWrittenSlice 0 x)
    rw [read]
    change O (e.symm x)=Z (s (restTimeWrittenSlice 0 x))
    rw [secRead];exact h
  change HasFDerivAt (O ∘ e.symm) _ (e q)
  rw [xy]
  simpa only [ContinuousLinearMap.zero_comp] using full.comp (e q) (rest_time_written_slice_hasFDerivAt 0 (e q))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_two_zero_first_field_slots_of_the_one_global_Dirac_booking_at_an_arbitrary_original_orbit_already_make_the_original_marked_charge_ratio_derivative_zero_in_its_own_center_chart_without_any_other_source_measurement
