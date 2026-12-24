import TOD2_FORWARD_KN_ACTUAL_THE_RAW_ADM_ERNST_AND_THE_ORIGINAL_KILLING_SECTION_DEFINE_ONE_GLOBAL_TRANSFORMED_METRIC_WHOSE_NATIVE_TENSOR_PULL_IS_THE_CERTIFIED_FORWARD_TRANSFORM_M83
import TOD2_FORWARD_KN_ACTUAL_EVERY_NATIVE_SECTION_CHART_OF_THE_ORIGINAL_SMOOTH_GRAPH_HAS_A_REAL_SMOOTH_CLOCK_AND_ITS_TRUE_FOUR_DIFFERENTIALS_AT_EVERY_POINT_NOT_ONLY_THE_CHART_CENTER_M81
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_PHYSICAL_FOUR_DIMENSIONAL_GAUSS_ADAPTATION_COMPUTES_BOTH_THE_TRUE_ATLAS_METRIC_AND_THE_COVARIANT_SHIFT_IN_EVERY_ORIGINAL_GRAPH_ROOM_M63
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_in_any_original_section_chart_everywhere_on_its_actual_domain_the_intrinsic_metric_rank_pull_is_the_registered_native_transformed_four_metric
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (y:E):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
    let g:=restMassActualNativeSpacetimeTensorPull s H.g
    let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ s)
    let δ:=registeredAngleD U (Real.pi/2)
    let G:=registeredAngleMetric g U (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2)
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    restActualGraphProjection y∈e.target → 1+g y 0 0≠0 →
    ContMDiffAt NativeSpaceTimeModel STModel ∞ s y ∧
      (mfderiv NativeSpaceTimeModel STModel s y) (eAxis 0)=D.a⁻¹ • H.T (s y) ∧
      restMassActualNativeSpacetimeTensorPull s (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) y=G y:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro W s g U δ G ss ei target safe
  let L:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel s y
  let T:E:=D.a⁻¹ • H.T (s y)
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)
  obtain ⟨sc,_,dd⟩:=kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss ei target
  have time:L (eAxis 0)=T:=kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e y (sc.mdifferentiableAt (by simp))
  have clock(i:Ix4):dt (L (eAxis i))=stationTime i:=by
    change (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)) (mfderiv NativeSpaceTimeModel STModel s y (eAxis i))=_
    rw [dd];fin_cases i <;> rfl
  refine ⟨sc,time,?_⟩
  ext i j
  change knActualOriginalSectionTransformedMetricCLM (H.g (s y)) T dt (δ y) (L (eAxis i)) (L (eAxis j))=
    actualRankMetric (g y) stationTime (actualRecoveryNativeGaugeFromOldMetric g δ y) (δ y) i j
  rw [kn_actual_the_native_gauge_in_an_adapted_section_equals_the_invariant_expression_with_its_own_clock g δ y safe]
  exact kn_actual_the_rank_metric_from_one_true_old_metric_the_original_Killing_vector_and_the_original_clock_is_its_full_registered_four_matrix_in_every_adapted_tangent_frame (H.g (s y)) L T dt (δ y) time clock i j

theorem kn_actual_the_original_section_itself_measures_the_true_transformed_four_metric_spatial_restriction_and_covariant_shift_on_whole_registered_open_charts
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (q:OrbitSpace H.flow H.outside) (x:SpaceModel):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=A.chart q
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
    let κ:=fun q=>(σ q).val
    let y:=restTimeWrittenSlice 0 x
    let g:=restMassActualNativeSpacetimeTensorPull s H.g
    let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ s)
    let δ:=registeredAngleD U (Real.pi/2)
    let G:=registeredAngleMetric g U (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2)
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    x∈e.target → 1+g y 0 0≠0 →
    knActualOriginalSectionIntrinsicMetric A κ met q x=restMassPhysicalSpatialBlock G y ∧
      knActualOriginalSectionCovector A κ (fun p=>met p (D.a⁻¹ • H.T p)) q x=fun i=>G y 0 i.succ:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e W s κ y g U δ G met ss ei target safe
  have sy:restActualGraphProjection y∈e.target:=by change restActualGraphProjection (restTimeWrittenSlice 0 x)∈_;rwa [rest_actual_graph_projection_slice]
  obtain ⟨sc,time,raw⟩:=kn_actual_in_any_original_section_chart_everywhere_on_its_actual_domain_the_intrinsic_metric_rank_pull_is_the_registered_native_transformed_four_metric H D σ e y ss ei sy safe
  have sd:MDifferentiableAt NativeSpaceTimeModel STModel s y:=sc.mdifferentiableAt (by simp)
  obtain ⟨cent,sp⟩:=kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e x sd
  have center_eq:s y=(κ ∘ e.symm) x:=cent
  have reg(i j:Ix4):met (s y) (mfderiv NativeSpaceTimeModel STModel s y (eAxis i)) (mfderiv NativeSpaceTimeModel STModel s y (eAxis j))=G y i j:=congrArg (fun m:FourMatrix=>m i j) raw
  constructor
  · ext i j
    have z:=reg i.succ j.succ
    rw [sp i,sp j,center_eq] at z
    exact z
  · funext i
    have z:=reg 0 i.succ
    rw [time,sp i] at z
    change met (s y) (D.a⁻¹ • H.T (s y)) (mfderiv NativeSpaceModel STModel (κ ∘ e.symm) x (endUnitAxis i))=G y 0 i.succ at z
    rw [center_eq] at z
    exact z

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_in_any_original_section_chart_everywhere_on_its_actual_domain_the_intrinsic_metric_rank_pull_is_the_registered_native_transformed_four_metric
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_section_itself_measures_the_true_transformed_four_metric_spatial_restriction_and_covariant_shift_on_whole_registered_open_charts
