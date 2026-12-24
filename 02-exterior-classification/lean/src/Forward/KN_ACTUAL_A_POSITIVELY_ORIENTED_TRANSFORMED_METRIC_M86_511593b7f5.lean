import TOD2_FORWARD_KN_ACTUAL_EVERY_ORBIT_CHART_REGISTERS_ALL_TEN_ENTRIES_OF_THE_SAME_GLOBAL_TRANSFORMED_METRIC_AND_ITS_SAME_PHYSICAL_SECTION_AND_KILLING_COVECTOR_ON_THE_WHOLE_OPEN_ROOM_M85
import TOD2_FORWARD_KN_ACTUAL_AFTER_POSITIVE_ADM_RETIMING_EACH_GIVEN_ORIGINAL_SPATIAL_SECTION_CHART_ITSELF_IS_A_TRUE_STATIONARY_SOURCE_BOX_WITHOUT_AN_UNKNOWN_CHANGE_OF_CLOCK_OR_ORBIT_M85
import TOD2_FORWARD_KN_ACTUAL_THE_MARKED_RAW_SOURCE_EQUATIONS_HOLD_FOR_THE_LITERAL_NATIVE_GAUGE_ROTATED_FARADAY_AND_ITS_OWN_ORIENTED_PHYSICAL_DUAL_IN_EVERY_GIVEN_POSITIVE_ADM_BOX_M85
import TOD2_FORWARD_KN_ACTUAL_ON_THE_ENTIRE_TRUE_AFFINE_STATIONARY_SOURCE_CELL_THE_PHYSICAL_ORIENTATION_IS_ALREADY_FIXED_BY_ITS_SINGLE_CENTER_DETERMINANT_WITH_NO_CHART_REFLECTION_WHEN_POSITIVE_M86
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_a_genuine_given_marked_positive_orbit_chart_of_the_physical_section_keeps_all_its_coordinates_in_both_the_full_source_electrovac_equations_and_the_whole_transformed_metric
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (q:OrbitSpace H.flow H.outside) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (qe:q∈e.source) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let p:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
    let y:=actualAxisRepack.symm (0,e q)
    let f:=extChartAt STModel p.val ∘ s
    let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ s)
    let δ:=registeredAngleD U (Real.pi/2)
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    0<o.sign p.val (f y)*(actualChartJacobian f y).det →
    (∀x∈H.outside,0<1+H.g x (α • H.T x) (α • H.T x)) →
    ∃P:ActualAffinePhysicalBox H' p,P.q=e q ∧ P.dom⊆restActualGraphProjection ⁻¹' e.target ∧
      (∀z,(P.read z).val=s z) ∧
      ActualOriginalRotationChart P.dom P.metric (knActualRawPhysicalMarkedErnst H D ∘ s)
        (fun z=>Complex.mk (Real.cos θ) (Real.sin θ)*P.originalPhi (fun x=>α*D.electric x) (fun x=>α*D.magnetic x) z)
        (actualRecoveryNativeOriginalComplexTensor s E₀ (actualOrientedDual D.orientation H.g E₀))
        (P.originalCorrected (fun x=>α*D.electric x) (fun x=>α*D.magnetic x)) ∧
      ∀z∈P.dom,0<1+P.metric z 0 0 ∧
        (mfderiv NativeSpaceTimeModel STModel s z) (eAxis 0)=α • H.T (s z) ∧
        restMassActualNativeSpacetimeTensorPull s met z=
          registeredAngleMetric P.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric δ) (Real.pi/2) z:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' reg p o s y f E₀ U δ met ss ec ei ori gap
  obtain ⟨P,Pq,room,pr,all⟩:=kn_actual_an_arbitrary_smooth_orbit_chart_of_the_given_section_is_itself_a_genuine_Maxwell_source_box_in_the_positive_ADM_clock_at_its_own_physical_center H D σ sec q e qe ss ec ei
  have wr:(fun z:E=>(P.read z).val)=s:=funext pr
  have F:P.coordinates=f:=by funext z;change extChartAt STModel p.val (P.read z).val=extChartAt STModel p.val (s z);rw [pr]
  have mark:0<o.sign p.val (P.coordinates (actualAxisRepack.symm (0,P.q)))*(actualChartJacobian P.coordinates (actualAxisRepack.symm (0,P.q))).det:=by rw [F,Pq];exact ori
  have good:=(kn_actual_one_physical_orientation_sign_at_the_center_already_fixes_every_other_point_of_the_original_stationary_box_without_relabeling_a_single_spatial_or_clock_coordinate P o).1.mp mark
  obtain ⟨_,box⟩:=kn_actual_every_given_oriented_ADM_source_box_owns_the_literal_original_rank_transform_equations_for_its_actual_phased_Faraday_Hodge_and_registered_gravitational_potential H D θ p P good
  rw [wr] at box
  refine ⟨P,Pq,room,pr,box,?_⟩
  intro z hz
  have g:P.metric z=restMassActualNativeSpacetimeTensorPull s H.g z:=all z hz H.g
  have t:P.metric z 0 0=H.g (s z) (α • H.T (s z)) (α • H.T (s z)):=by
    rw [kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H' P z hz]
    change H.g (P.read z).val (α • H.T (P.read z).val) (α • H.T (P.read z).val)=_
    rw [pr]
  have safe:0<1+P.metric z 0 0:=by rw [t];exact gap _ ((restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).property)
  have safe':1+restMassActualNativeSpacetimeTensorPull s H.g z 0 0≠0:=by rw [←g];exact safe.ne'
  obtain ⟨_,gen,rank⟩:=kn_actual_in_any_original_section_chart_everywhere_on_its_actual_domain_the_intrinsic_metric_rank_pull_is_the_registered_native_transformed_four_metric H D σ e z ss ei (room hz) safe'
  refine ⟨safe,gen,rank.trans ?_⟩
  change actualRankMetric (restMassActualNativeSpacetimeTensorPull s H.g z) stationTime
    (actualRecoveryNativeGaugeFromOldMetric (restMassActualNativeSpacetimeTensorPull s H.g) δ z) (δ z)=
    actualRankMetric (P.metric z) stationTime (actualRecoveryNativeGaugeFromOldMetric P.metric δ z) (δ z)
  rw [kn_actual_the_native_gauge_in_an_adapted_section_equals_the_invariant_expression_with_its_own_clock _ _ z safe',
      kn_actual_the_native_gauge_in_an_adapted_section_equals_the_invariant_expression_with_its_own_clock _ _ z safe.ne',g]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_genuine_given_marked_positive_orbit_chart_of_the_physical_section_keeps_all_its_coordinates_in_both_the_full_source_electrovac_equations_and_the_whole_transformed_metric
