import TOD2_FORWARD_KN_ACTUAL_THE_SAME_RAW_STATIONARY_SECTION_AND_ITS_REAL_ERNST_GRAVITATIONAL_FIELD_BUILD_ONE_GLOBAL_SECOND_COMPLEX_ELECTROMAGNETIC_TWO_FORM_ON_THE_UNCHANGED_PHYSICAL_SPACETIME_M91
import integration_tod3.StationaryRankPhysicalMaxwell
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


open KNConverse

theorem kn_actual_the_four_dimensional_written_Hodge_depends_only_on_the_metric_and_two_form_at_one_event
    (g k F B:Cov2) (y:E) (gm:g y=k y) (fm:F y=B y):
    hodgeTwo g F y=hodgeTwo k B y:=by
  ext i j
  have pair:physicalPointDual (g y) (F y) 1=physicalPointDual (k y) (B y) 1:=by rw [gm,fm]
  simpa only [physicalPointDual_eq_coord,one_mul] using congrArg (fun X:FourMatrix=>X i j) pair

theorem kn_actual_the_global_second_field_in_the_true_spacetime_and_its_companion_are_the_two_Hodge_rows_of_the_intrinsic_transformed_metric_in_each_of_its_own_original_oriented_spatial_graph_charts
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (q:H.actualOutsideOpen):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let p:H'.outside:=⟨q.val,reg.symm ▸ q.property⟩
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
    let g:=restMassActualNativeSpacetimeTensorPull s H.g
    let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ s)
    let G:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let Z:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∀P:ActualAffinePhysicalBox H' p,(∀z,(P.read z).val=s z) →
    (∀z∈P.dom,0<o.sign p.val (P.coordinates z)*(actualChartJacobian P.coordinates z).det) →
    ∀y∈P.dom,restActualGraphProjection y∈e.target → 1+g y 0 0≠0 → U y≠0 →
    hodgeTwo (P.pullOriginal G) (P.pullOriginal (fun x=>(Z x).1)) y=P.pullOriginal (fun x=>(Z x).2) y:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' reg o p W s g U G Z ss ei P marked positive y hy target gap un
  let a:=fun x=>α*D.electric x
  let b:=fun x=>α*D.magnetic x
  let HR:=knActualPhysicalCorrectedRealTwo H' o a b
  let HI:=actualCorrectedTwistTwo H' o a b
  let K:=P.originalCorrected a b
  let t:=Real.pi/2
  let δ:=registeredAngleD U t
  let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g δ
  let c:=fun z=> -(star (U z)/(2*U z))
  let V:=rankScaledField c (fun _=>stationTime) (w t) δ K
  let B:=registeredAngleMetric g U w t
  have read (F:MetricField M):P.pullOriginal F y=restMassActualNativeSpacetimeTensorPull s F y:=by
    rw [←show (fun z:E=>(P.read z).val)=s from funext marked]
    exact kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns P F y hy
  have orig:P.metric y=g y:=read H.g
  have hr:K y=actualRecoveryNativeOriginalComplexTensor s HR HI y:=by
    rw [←show (fun z:E=>(P.read z).val)=s from funext marked]
    exact kn_actual_every_true_Hodge_oriented_stationary_box_reads_one_actual_corrected_Killing_two_form_and_its_real_twist_on_the_very_same_original_four_tangent_columns P o positive a b y hy
  have met:P.pullOriginal G y=B y:=(read G).trans (kn_actual_in_any_original_section_chart_everywhere_on_its_actual_domain_the_intrinsic_metric_rank_pull_is_the_registered_native_transformed_four_metric H D σ e y ss ei target gap).2.2
  have measured:=kn_actual_the_second_physical_Field_and_its_companion_built_globally_from_the_original_Killing_tensor_are_the_literal_registered_second_field_on_every_actual_chart_of_the_same_normalized_section H D σ e y ss ei target gap un
  rw [kn_actual_the_literal_second_registered_complex_field_at_the_horizontal_parameter_is_one_true_rank_pull_of_the_unrotated_gravitational_two_form_with_the_unique_Ernst_coefficient U (actualRecoveryNativeOriginalComplexTensor s HR HI) w y un,←hr] at measured
  have reco:actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z x).1) (fun x=>(Z x).2) y=V y:=measured
  have w0:(∑i,stationTime i*w t y i)=1-δ y:=by simp [stationTime,w,actualRecoveryNativeGaugeFromOldMetric]
  have dp:0<δ y:=by
    change 0<Complex.normSq (chiAngle (U y) t)
    rw [kn_sZero_actual_angle_uses_U];exact Complex.normSq_pos.mpr un
  have old:=P.originalCorrected_dual a b y hy
  have ore:hodgeTwo g (readRealTwo K) y=readImagTwo K y:=
    (kn_actual_the_four_dimensional_written_Hodge_depends_only_on_the_metric_and_two_form_at_one_event g P.metric _ _ y orig.symm rfl).trans old.1
  have oim:hodgeTwo g (readImagTwo K) y= -readRealTwo K y:=
    (kn_actual_the_four_dimensional_written_Hodge_depends_only_on_the_metric_and_two_form_at_one_event g P.metric _ _ y orig.symm rfl).trans old.2
  have gd:(g y).det<0:=by rw [←orig];exact P.metric_negative y hy
  have h:hodgeTwo B (readRealTwo V) y=readImagTwo V y:=actual_rank_phase_Hodge c (fun _=>stationTime) (w t) δ g K y dp w0 gd ore oim
  have rr:P.pullOriginal (fun x=>(Z x).1) y=readRealTwo V y:=(read _).trans (congrArg complexReMatrix reco)
  have ri:P.pullOriginal (fun x=>(Z x).2) y=readImagTwo V y:=(read _).trans (congrArg complexImMatrix reco)
  exact (kn_actual_the_four_dimensional_written_Hodge_depends_only_on_the_metric_and_two_form_at_one_event _ _ _ _ y met rr).trans (h.trans ri.symm)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_global_second_field_in_the_true_spacetime_and_its_companion_are_the_two_Hodge_rows_of_the_intrinsic_transformed_metric_in_each_of_its_own_original_oriented_spatial_graph_charts
