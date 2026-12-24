import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_INVERSE_KILLING_PRODUCT_PAYS_THE_TRUE_AMBIENT_METRIC_JET_LORENTZ_SIGNATURE_AND_CONNECTION_OF_THE_GLOBAL_HO_H9BF0D24593_M112
import TOD2_FORWARD_KN_ACTUAL_EVERY_GENUINE_POSITIVE_ADM_SECTION_BOX_OWNS_ITS_FULL_PHYSICAL_HORIZONTAL_METRIC_AND_REAL_STATIONARY_COLUMN_THROUGHOUT_ITS_NATIVE_CHART_WITHOUT_RESELECTING_THE_ERNST_ROOM_M111
import integration_tod3.RecoveryActualTheOriginalOldChartAndQZeroPositiveBuildTheMetricConnectionOfItsPrescribedNativeGauge
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_STATIONARY_ERNST_CHART_AND_THE_SPACELIKENESS_OF_ITS_TRUE_HORIZONTAL_SECTION_ALONE_PRODUCE_THE_FULL_NATIVE__H230B36AD08_M110
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci StationaryRotation StationaryTransform ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_given_Ernst_room_produces_the_native_physical_ambient_metric_connection_at_the_event_of_the_original_section_and_the_same_chart_point_without_geometric_certificates
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
    let Er:=knActualRawPhysicalMarkedErnst H D∘s
    let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∀(d:H'.outside)(P:ActualAffinePhysicalBox H' d),(∀z,(P.read z).val=s z) →
    ∀(Φ:E→ℂ)(F K:E→Two),ActualOriginalRotationChart P.dom P.metric Er Φ F K →
    (∀z∈P.dom,0<1+P.metric z 0 0) →
    (∀x:M,∀u v:TVec x,met x u v=met x v u) ∧
    ∀a∈e.target,restTimeWrittenSlice 0 a∈P.dom →
      let p:=κ (e.symm a)
      let χ:=extChartAt STModel p
      MetricConnectionAt (coordTensor met p) (χ p):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro κ met W s Er H' ss ec ei d P reads Φ F K src safe
  have sb(x:M)(u w:TVec x):met x u w=met x w u:=by
    change _ * (H.g x _ _) = _ * (H.g x _ _)
    exact congrArg (fun a:ℝ=>_ * a) (actualMetric_symmetry H.g H.lorentz x _ _)
  refine ⟨sb,?_⟩
  intro a ha hv p χ
  let y:=restTimeWrittenSlice 0 a
  let O:=P.dom∩restActualGraphProjection ⁻¹' e.target
  have openO:IsOpen O:=src.ernst.isOpen.inter (e.open_target.preimage restActualGraphProjection.continuous)
  have ey:restActualGraphProjection y∈e.target:=(rest_actual_graph_projection_slice 0 a).symm ▸ ha
  have inO:y∈O:=⟨hv,ey⟩
  have native:=( kn_actual_every_supplied_genuine_ADM_actual_section_room_with_the_actual_read_map_itself_owns_the_full_horizontal_metric_and_stationary_time_column_on_its_native_chart H D σ e ss ec ei d P reads safe)
  let U:=originalU Er
  let t:=Real.pi/2
  let G:=registeredAngleMetric P.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U t)) t
  have rt:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart P.dom P.metric Er Φ F K src safe
  have wc:=rest_mass_actual_original_graph_global_product_smooth_both_ways D.product (fun q=>(D.product.symm (σ q)).1) (contMDiff_fst.comp (D.productInverseSmooth.comp ss)) D.productSmooth D.productInverseSmooth
  obtain ⟨conn,_,_,_⟩:=kn_actual_a_true_regular_native_stationary_product_generates_its_full_original_ambient_metric_jets_connection_and_Lorentz_signature_in_the_native_chart_of_the_matching_physical_event_without_a_second_regularity_assumption H W e D.a⁻¹ (inv_ne_zero D.a0.ne') wc.1 wc.2 ec ei met sb O openO G
    (fun i j=>(rt.1 i j).mono (fun _ hz=>hz.1)) (fun _ hz=>rt.2.1 _ hz.1) y inO ey (fun z hz=>(native z hz).2.1)
  have sc:MDifferentiableAt NativeSpaceTimeModel STModel s y:=
    ((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp y
      (((rest_mass_actual_product_chart_read_smooth W e D.a⁻¹ wc.1 ei) y ey).contMDiffAt
        ((e.open_target.preimage restActualGraphProjection.continuous).mem_nhds ey))).mdifferentiableAt (by simp)
  have point:s y=p:=(kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e a sc).1
  change MetricConnectionAt (coordTensor met (s y)) (extChartAt STModel (s y) (s y)) at conn
  rw [point] at conn
  exact conn
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_given_Ernst_room_produces_the_native_physical_ambient_metric_connection_at_the_event_of_the_original_section_and_the_same_chart_point_without_geometric_certificates
