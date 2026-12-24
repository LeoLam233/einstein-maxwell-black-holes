import TOD2_FORWARD_KN_ACTUAL_ONE_INTRINSIC_RANK_PULL_OF_THE_ORIGINAL_METRIC_AND_THE_SAME_SECTION_CLOCK_READS_THE_WHOLE_TRANSFORMED_METRIC_IN_FOUR_REAL_DIRECTIONAL_COLUMNS_M82
import TOD2_FORWARD_KN_ACTUAL_THE_PRESCRIBED_PHYSICAL_SECTION_PRODUCT_HAS_THE_NORMALIZED_ORIGINAL_KILLING_CLOCK_AND_THE_EXACT_THREE_TANGENT_COLUMNS_OF_THE_SAME_TRUE_ZERO_SECTION_M82
import TOD2_FORWARD_KN_ACTUAL_THE_UNSCALED_ADM_HARMONIC_ERNST_SCALAR_IS_THE_ORIGINAL_PHYSICAL_KILLING_SQUARE_BOTH_REAL_POTENTIALS_AND_TWIST_ON_THE_SA_H8AF3E9D353_M73
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The full original four-dimensional metric after the physical rank
pull. The clock in this definition is the clock of the very same
section, even in a chart with time shear. -/
def knActualPhysicalTransformedOriginalMetricOnTheWholeDOC
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen):MetricField M:=
  fun x=>knActualOriginalSectionTransformedMetricCLM (H.g x) (D.a⁻¹ • H.T x)
    (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x)
    (Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2)))

theorem kn_actual_the_same_old_metric_Killing_vector_Ernst_and_normalized_section_clock_produce_the_complete_global_transformed_metric_in_every_canonical_original_tangent_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (p:H.actualOutsideOpen):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=H.actualOrbitProjection p
    let e:=A.chart q
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
    let f:=actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W e D.a⁻¹)
    let y:=f p.val
    let g:=restMassActualNativeSpacetimeTensorPull s H.g
    let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ s)
    let δ:=registeredAngleD U (Real.pi/2)
    let G:=registeredAngleMetric g U (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2)
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target → 1+g y 0 0≠0 →
    restMassActualNativeSpacetimeTensorPull s (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) y=G y:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro q e W s f y g U δ G ss es ei safe
  let L:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel s y
  let T:E:=D.a⁻¹ • H.T (s y)
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)
  obtain ⟨xy,_,_,_,sc,_,_,_⟩:=actual_recovery_a_genuine_smooth_section_produces_all_four_real_coordinate_directions_at_every_original_point H D σ A p ss es ei
  have sx:s y=p.val:=xy
  have time:L (eAxis 0)=T:=
    kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e y (sc.mdifferentiableAt (by simp))
  have cc:=actual_recovery_original_clock_all_spaces_and_lapse_derivatives_on_the_same_native_static_section H D σ A (fun _=>0) p ss es ei contDiffOn_const
  have clock(i:Ix4):dt (L (eAxis i))=stationTime i:=by
    have h:((mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) p.val):E→L[ℝ]ℝ) (L (eAxis i))=(eAxis i) 0:=(cc.2 (eAxis i)).1
    change ((mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)):E→L[ℝ]ℝ) (L (eAxis i))=_
    rw [sx,h]
    fin_cases i <;> rfl
  have w:=kn_actual_the_native_gauge_in_an_adapted_section_equals_the_invariant_expression_with_its_own_clock g δ y safe
  ext i j
  change knActualOriginalSectionTransformedMetricCLM (H.g (s y)) T dt (δ y) (L (eAxis i)) (L (eAxis j))=
    actualRankMetric (g y) stationTime (actualRecoveryNativeGaugeFromOldMetric g δ y) (δ y) i j
  rw [w]
  exact kn_actual_the_rank_metric_from_one_true_old_metric_the_original_Killing_vector_and_the_original_clock_is_its_full_registered_four_matrix_in_every_adapted_tangent_frame (H.g (s y)) L T dt (δ y) time clock i j

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_old_metric_Killing_vector_Ernst_and_normalized_section_clock_produce_the_complete_global_transformed_metric_in_every_canonical_original_tangent_chart
