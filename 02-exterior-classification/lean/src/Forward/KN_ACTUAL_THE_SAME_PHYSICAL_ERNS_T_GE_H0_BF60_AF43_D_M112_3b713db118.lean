import TOD2_FORWARD_KN_ACTUAL_THE_IDENTICAL_POSITIVELY_MARKED_NATIVE_GRAPH_HAS_THE_ORIGINAL_METRIC_ALL_ANGULAR_CURVATURE_AND_ELECTRIC_SLOTS_THE_TRUE__HE5177DCCFF_M112
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_HODGE_MARKED_SPATIAL_QUOTIENT_TENSORS_AND_THEIR_GENUINE_RAW_ERNST_AND_KILLING_SLOTS_GIVE_IDENTICAL_BOTH_VECTOR_H9C348CFD6F_M111
import TOD2_FORWARD_KN_ACTUAL_THE_POSITIVE_PHYSICAL_HORIZONTAL_GRAM_OF_THE_GENUINE_SECTION_REMAINS_POSITIVE_IN_EVERY_NATIVE_ORBIT_CHART_FOR_EACH_NONZERO_SPATIAL_VECTOR_NOT_ONLY_ON_THE_DETERMINANT_M110
import integration_tod3.RecoveryActualCanonicalNativeStaticGaugeReadsItsCovariantShiftDirectlyFromTheOldMetric
namespace EMClassification.Tod3.Recovery
open PairedGeometry SwitchedFlux SpinEnd
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_genuine_Hodge_marked_source_chamber_of_the_original_horizontal_graph_pays_its_own_true_raised_field_and_curl_and_both_native_Riemannian_divergences_and_scalar_curvature_in_the_same_coordinates
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (lapse:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (q:OrbitSpace H.flow H.outside) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
    let y:=actualAxisRepack.symm (0,e q)
    let f:=extChartAt STModel pt.val ∘ s
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let κ:=fun v=>(σ v).val
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let Ω:MetricField M:=fun z=>(R z).1
    let B:MetricField M:=fun z=>(R z).2
    let b:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (α • H.T z)
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    0<o.sign pt.val (f y)*(actualChartJacobian f y).det →
    (∀z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ met q z) →
    (∀v,∀u:TangentSpace CutModel v,u≠0→0<met (κ v) (mfderiv CutModel STModel κ v u) (mfderiv CutModel STModel κ v u)) →
    ∃P:ActualAffinePhysicalBox H' pt,
      let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
      let U:=originalU Er
      let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
      let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*P.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
      let F:=actualRecoveryNativeOriginalComplexTensor s E₀ (actualOrientedDual D.orientation H.g E₀)
      let K:=P.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
      let t:=Real.pi/2
      let w:=actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U t)
      let G:=registeredAngleMetric P.metric U (fun _=>w) t
      let C₀:=actualRecoveryPrescribedNativeSpatialCurvature w U K
      let Rv:=registeredAngleSecond U K (fun _=>w) t
      let β:=fun z:E=>(writtenAngleQSecond (U z) t).im
      let ι:=restTimeWrittenSlice 0
      let y₀:=e q
      let he:=C.metric q
      let h:=fun v=>restMassPhysicalSpatialBlock G (ι v)
      let I:=fun v (i j:Ix3)=>(Rv (ι v) i.succ j.succ).im
      let Q:=fun v=>C₀ (ι v)
      let Qe:=restMassActualNativeSpatialSectionPull (κ∘e.symm) Ω
      let Be:=restMassActualNativeSpatialSectionPull (κ∘e.symm) B
      let covX:=knActualOriginalSectionCovector C κ b q
      let X:=fun v=>(actualRecoveryTrueProductShift G (ι v)).ofLp
      let sn:=restMassActualNativeSectionPointSign H D.orientation (κ∘e.symm)
      let Ee:=fun v i=>sn v*restActualSpatialCyclicDensity (Be v) i/actualHorizontalChartDensity he v
      let Ze:=fun v=>(he v)⁻¹ *ᵥ (Qe v *ᵥ ((he v)⁻¹ *ᵥ covX v))
      let E₂:=fun v=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h v) (I v)
      let c:=fun v=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h v) (Q v)
      let E₁:=fun v=>E₂ v-(β (ι v)/2) • c v
      let Z:=fun v=>(h v)⁻¹ *ᵥ (Q v *ᵥ X v)
      P.q=e q ∧ (∀z,(P.read z).val=s z) ∧ ι y₀∈P.dom ∧
      ActualOriginalRotationChart P.dom P.metric Er Φ F K ∧ (∀z∈P.dom,0<1+P.metric z 0 0) ∧
      (∀v,ι v∈P.dom→∀u:Tangent,u≠0→0<spinPhysicalQuadratic (h v) u) ∧
      he=ᶠ[𝓝 y₀]h ∧ Ee=ᶠ[𝓝 y₀]E₁ ∧ Ze=ᶠ[𝓝 y₀]Z ∧
      actualHorizontalIntrinsicDivergence he Ee y₀=actualHorizontalIntrinsicDivergence h E₁ y₀ ∧
      actualHorizontalIntrinsicDivergence he Ze y₀=actualHorizontalIntrinsicDivergence h Z y₀ ∧
      actualNativeFullScalarCurvature he y₀=actualNativeFullScalarCurvature h y₀ ∧
      (he y₀)⁻¹ *ᵥ covX y₀=X y₀:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e α H' reg pt o s y f met κ R Ω B b ss ec ei proper cm spatial
  obtain ⟨P,Pq,scope,center,read,src,safe,sg,rows⟩:=kn_actual_the_positively_marked_source_chart_of_the_same_genuine_horizontal_section_registers_every_original_native_metric_curvature_electric_and_Killing_row_and_the_native_Hodge_orientation_on_the_identical_room_from_both_true_sections H D σo σ os sec n un lapse C q θ ss ec ei proper cm
  let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
  let U:=originalU Er
  let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*P.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
  let F:=actualRecoveryNativeOriginalComplexTensor s E₀ (actualOrientedDual D.orientation H.g E₀)
  let K:=P.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
  let t:=Real.pi/2
  let w:=actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U t)
  let G:=registeredAngleMetric P.metric U (fun _=>w) t
  let C₀:=actualRecoveryPrescribedNativeSpatialCurvature w U K
  let Rv:=registeredAngleSecond U K (fun _=>w) t
  let ι:=restTimeWrittenSlice 0
  let y₀:=e q
  let he:=C.metric q
  let h:=fun v=>restMassPhysicalSpatialBlock G (ι v)
  let I:=fun v (i j:Ix3)=>(Rv (ι v) i.succ j.succ).im
  let Q:=fun v=>C₀ (ι v)
  let Qe:=restMassActualNativeSpatialSectionPull (κ∘e.symm) Ω
  let Be:=restMassActualNativeSpatialSectionPull (κ∘e.symm) B
  let covX:=knActualOriginalSectionCovector C κ b q
  let X:=fun v=>(actualRecoveryTrueProductShift G (ι v)).ofLp
  let sn:=restMassActualNativeSectionPointSign H D.orientation (κ∘e.symm)
  let β:=fun v=>(writtenAngleQSecond (U (ι v)) t).im
  have target(v:SpaceModel) (hv:ι v∈P.dom):v∈e.target:=by
    have h':restActualGraphProjection (ι v)∈e.target:=scope hv
    simpa only [ι,rest_actual_graph_projection_slice] using h'
  have sc:ContMDiff CutModel STModel ∞ κ:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  have ps(v:SpaceModel) (hv:ι v∈P.dom):∀u:Tangent,u≠0→0<spinPhysicalQuadratic (h v) u:=by
    have g:he v=h v:=(rows v hv).1
    rw [←g,show he v=restMassActualNativeSpatialSectionPull (κ∘e.symm) met v from cm v]
    exact kn_actual_the_native_metric_of_the_actual_immersed_spacelike_section_is_positive_everywhere_in_each_of_its_real_orbit_charts_without_assuming_a_separate_coordinate_positivity κ met e v (target v hv) sc ec ei spatial
  have conn:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart P.dom P.metric Er Φ F K src safe
  have sym (z:E):(G z).transpose=G z:=actual_registered_metric_symmetry P.metric U (fun _=>w) src.gSymm t z
  have ics:ContDiff ℝ ∞ ι:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have near:∀ᶠ v in 𝓝 y₀,ι v∈P.dom:=ics.continuous.continuousAt (src.ernst.isOpen.mem_nhds center)
  have me:he=ᶠ[𝓝 y₀]h:=near.mono (fun v hv=>(rows v hv).1)
  have mag:Qe=ᶠ[𝓝 y₀]Q:=by
    filter_upwards [near] with v hv
    exact funext (fun i=>funext ((rows v hv).2.1 i))
  have cur:∀ᶠ v in 𝓝 y₀,∀i j,Be v i j=I v i j-(β v/2)*Q v i j:=near.mono (fun v hv=>(rows v hv).2.2.1)
  have lower:∀ᶠ v in 𝓝 y₀,covX v=(h v) *ᵥ X v:=by
    filter_upwards [near] with v hv
    funext i
    exact ((rows v hv).2.2.2 i).trans (actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G (ι v) (conn.2.2 _ hv) (conn.2.1 _ hv) (sym _) (ps v hv) i)
  have det(v:SpaceModel)(hv:ι v∈P.dom):IsUnit (h v).det:=by
    rw [←show he v=h v from (rows v hv).1]
    exact (C.metricPositive q v (target v hv)).ne'.isUnit
  have fields:=kn_actual_on_a_genuine_Hodge_marked_native_section_chart_both_global_Dirac_currents_their_true_divergences_and_the_full_scalar_are_the_ones_computed_from_the_same_original_Ernst_section_fields_by_equality_of_germs he h Be Q Qe I β covX X sn y₀ me mag sg cur lower (det y₀ center) (near.mono det)
  exact ⟨P,Pq,read,center,src,safe,ps,me,fields⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_Hodge_marked_source_chamber_of_the_original_horizontal_graph_pays_its_own_true_raised_field_and_curl_and_both_native_Riemannian_divergences_and_scalar_curvature_in_the_same_coordinates
