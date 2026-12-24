import TOD2_FORWARD_KN_ACTUAL_A_POSITIVELY_ORIENTED_ORIGINAL_SECTION_CHART_KEEPS_ITS_EXACT_COORDINATES_IN_THE_RAW_ADM_EINSTEIN_MAXWELL_SOURCE_AND_THE_FULL_HORIZONTALLY_TRANSFORMED_METRIC_M86
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_every_supplied_genuine_ADM_actual_section_room_with_the_actual_read_map_itself_owns_the_full_horizontal_metric_and_stationary_time_column_on_its_native_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let U:=originalU (knActualRawPhysicalMarkedErnst H D∘s)
    let δ:=registeredAngleD U (Real.pi/2)
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∀(p:H'.outside)(P:ActualAffinePhysicalBox H' p), (∀z,(P.read z).val=s z) →
    let O:=P.dom∩restActualGraphProjection ⁻¹' e.target
    let G:=registeredAngleMetric P.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric δ) (Real.pi/2)
    (∀z∈P.dom,0<1+P.metric z 0 0) →
      ∀z∈O,(mfderiv NativeSpaceTimeModel STModel s z) (eAxis 0)=α • H.T (s z) ∧
        restMassActualNativeSpacetimeTensorPull s met z=G z ∧
        ∀B:MetricField M,P.pullOriginal B z=restMassActualNativeSpacetimeTensorPull s B z:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro α H' W s met U δ ss ec ei p P read O G safe z hz
  let h:=fun q=>(D.product.symm (σ q)).1
  have ts:ContMDiff CutModel RModel ∞ h:=contMDiff_fst.comp (D.productInverseSmooth.comp ss)
  obtain ⟨ws,wi⟩:=rest_mass_actual_original_graph_global_product_smooth_both_ways D.product h ts D.productSmooth D.productInverseSmooth
  have hq:s z∈(extChartAt STModel p.val).source:=(read z) ▸ P.physical z hz.1
  obtain ⟨V,_,zv,_,_,_,_,tensor⟩:=rest_mass_actual_product_native_true_ambient_window (H:=H) W e α (inv_ne_zero D.a0.ne') ws wi ec ei z hz.2 p.val hq
  have coords:P.coordinates=extChartAt STModel p.val∘s:=by
    funext x
    change extChartAt STModel p.val (P.read x).val=extChartAt STModel p.val (s x)
    rw [read]
  have all(B:MetricField M):P.pullOriginal B z=restMassActualNativeSpacetimeTensorPull s B z:=by
    change actualCoordinatePull P.coordinates (coordTensor B p.val) z=_
    rw [coords]
    exact (tensor B zv).symm
  have g:P.metric z=restMassActualNativeSpacetimeTensorPull s H.g z:=all H.g
  have ok:1+restMassActualNativeSpacetimeTensorPull s H.g z 0 0≠0:=by rw [←g];exact (safe z hz.1).ne'
  obtain ⟨_,clk,rank⟩:=kn_actual_in_any_original_section_chart_everywhere_on_its_actual_domain_the_intrinsic_metric_rank_pull_is_the_registered_native_transformed_four_metric H D σ e z ss ei hz.2 ok
  refine ⟨clk,rank.trans ?_,all⟩
  change actualRankMetric (restMassActualNativeSpacetimeTensorPull s H.g z) stationTime
    (actualRecoveryNativeGaugeFromOldMetric (restMassActualNativeSpacetimeTensorPull s H.g) δ z) (δ z)=
      actualRankMetric (P.metric z) stationTime (actualRecoveryNativeGaugeFromOldMetric P.metric δ z) (δ z)
  rw [kn_actual_the_native_gauge_in_an_adapted_section_equals_the_invariant_expression_with_its_own_clock _ _ z ok,
    kn_actual_the_native_gauge_in_an_adapted_section_equals_the_invariant_expression_with_its_own_clock _ _ z (safe z hz.1).ne',g]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_supplied_genuine_ADM_actual_section_room_with_the_actual_read_map_itself_owns_the_full_horizontal_metric_and_stationary_time_column_on_its_native_chart
