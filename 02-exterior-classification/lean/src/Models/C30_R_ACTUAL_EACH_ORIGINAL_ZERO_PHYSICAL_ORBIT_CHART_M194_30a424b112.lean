import TOD2_C30R_ACTUAL_THE_TRUE_FINAL_SECTION_NORMAL_AND_THE_SAME_REGISTERED_DIRAC_FRAME_IDENTIFY_THE_SPATIAL_ENERGY_AND_CARTAN_COMPONENT_IN_THE_ORIGINAL_SPACETIME_RADIAL_BARRIER_M166
import TOD2_FORWARD_KN_ACTUAL_STATIONARY_ZERO_SECOND_FORM_OF_THE_TRUE_ORIGINAL_SECTION_FORCES_THE_PHYSICAL_MIXED_ROW_TO_BE_KILLING_IN_EVERY_NATIVE_SPATIAL_CHART_M43
import TOD2_FORWARD_KN_ACTUAL_EVERY_ORBIT_CHART_REGISTERS_ALL_TEN_ENTRIES_OF_THE_SAME_GLOBAL_TRANSFORMED_METRIC_AND_ITS_SAME_PHYSICAL_SECTION_AND_KILLING_COVECTOR_ON_THE_WHOLE_OPEN_ROOM_M85
import integration_tod3.SpinActualNativeDiracMetricGerm

/-! A single original Dirac measurement pays the original slice second form and its
physical stationary Killing covector jet at that point. It does not assert that an
orthonormal frame paid at one point already measures the Dirac costs next door. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry StationaryRotation
  StationaryTransform StationaryRicci ChartCovariance KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem same_covariant_one_form_derivative_of_equal_metric_and_field_germs
    (h g:SpatialCov2) (ξ ζ:SpaceModel→Tangent) (x:SpaceModel)
    (mh:h=ᶠ[𝓝 x]g) (mv:ξ=ᶠ[𝓝 x]ζ):actualRecoveryCovectorJet h ξ x=actualRecoveryCovectorJet g ζ x:=by
  have der(j:Ix3):(fun y=>ξ y j)=ᶠ[𝓝 x](fun y=>ζ y j):=mv.mono (fun _ r=>congrFun r j)
  have dn(i j:Ix3):normCutSpatialPartial (fun y=>ξ y j) x i=normCutSpatialPartial (fun y=>ζ y j) x i:=
    congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) (der j).fderiv_eq
  ext i j
  change normCutSpatialPartial (fun y=>ξ y j) x i-(∑k:Ix3,actualNativeSpinGamma h i x k j*ξ x k)=
    normCutSpatialPartial (fun y=>ζ y j) x i-(∑k:Ix3,actualNativeSpinGamma g i x k j*ζ x k)
  rw [dn,actual_native_spin_Gamma_metric_germ mh i,mv.self_of_nhds]

theorem kn_actual_the_original_dirac_zero_at_its_own_orbit_event_alone_forces_the_true_full_horizontal_second_form_to_vanish_before_model_development_and_makes_the_first_jet_of_the_original_intrinsic_stationary_shift_skew_at_this_same_point
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ) (q:OrbitSpace H.flow H.outside)
    (S₀:ActualPairSlot) (K:M3) (Ef X db:V3) (b:ℝ)
    (mark:KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q S₀ K Ef X db b) (zero:defectQuadratic S₀=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z)) q
    let x:=e q
    let J:=actualRecoveryCovectorJet (C.metric q) ξ x
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀y∈e.target,C.metric q y=knActualOriginalSectionIntrinsicMetric C κ met q y) →
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q x) v) →
    K=0 ∧ J+J.transpose=0 ∧
      let α:=D.a⁻¹
      let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
      let eqr:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
      let pt:H'.outside:=⟨(σ q).val,eqr.symm ▸ (σ q).property⟩
      let j:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
      let U:=originalU (knActualRawPhysicalMarkedErnst H D∘j)
      let δ:=registeredAngleD U (Real.pi/2)
      let v:=restTimeWrittenSlice 0
      ∃P:ActualAffinePhysicalBox H' pt,
        (∀z,(P.read z).val=j z) ∧ v x∈P.dom ∧
        let G:=registeredAngleMetric P.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric δ) (Real.pi/2)
        secondCoord G v ((restMassTrueGraphNormal G)∘v) x=0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e κ met ξ x J ss ei cm pos
  let α:=D.a⁻¹
  let j:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
  let U:=originalU (knActualRawPhysicalMarkedErnst H D∘j)
  let δ:=registeredAngleD U (Real.pi/2)
  let v:=restTimeWrittenSlice 0
  let y:=v x
  let g:=restMassActualNativeSpacetimeTensorPull j H.g
  let R:=registeredAngleMetric g U (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2)
  obtain ⟨P,_,read,inside,rot,safe,center,slots⟩:=mark
  let G:=registeredAngleMetric P.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric δ) (Real.pi/2)
  let F:=knActualNativeHorizontalSpinTetrad G y
  let L:=actualRecoveryNativeSpatialFrameBlock F
  let A:=actualRecoveryPrescribedNativeSpatialCurvature (actualRecoveryNativeGaugeFromOldMetric P.metric δ) U
    (P.originalCorrected (fun z=>α*D.electric z) (fun z=>α*D.magnetic z))
  let h:=fun z=>restMassPhysicalSpatialBlock G (v z)
  let r:=fun (z:SpaceModel)(i:Ix3)=>G (v z) 0 i.succ
  have posG:∀z:Tangent,z≠0→0<spinPhysicalQuadratic (h x) z:=by rwa [show h x=C.metric q x from center.symm]
  obtain ⟨plus,_,axes,_,kread,ks,_,_,_,_,_,_,cread,_,_⟩:=slots
  have erased:=actual_zero_defect_fields S₀ zero
  have kz:K=0:=(actual_same_shape_square_zero_iff K).mp (ks.trans erased.1)
  have cz:actualRecoveryNativeCurvatureInTrueFrame (A y) F=0:=cread.symm.trans erased.2.2.2.1
  have mk:knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G A F y=0:=kread.symm.trans kz
  have no:L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L=0:=by
    have free:knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G A F y=L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L:=by
      have cv(v:V3):cross3 v 0=0:=by funext i;fin_cases i <;> simp [cross3]
      have cost(N:ℝ)(v:V3):knActualHalfSymmetricShiftCrossCurvaturePrice N v 0=0:=by
        ext i j
        simp [knActualHalfSymmetricShiftCrossCurvaturePrice,cv]
      simp only [knActualOrthonormalCorrectedHorizontalShapeInTrueFrame,cz,cost,sub_zero,L]
    exact free.symm.trans mk
  have hl:IsUnit L.det:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe F 1 (by simpa only [one_mul] using plus) axes
  have ht:IsUnit L.transpose.det:=by rw [Matrix.det_transpose];exact hl
  have realK:knActualNativeOriginalSliceCoordinateShape G y=0:=by
    let A₀:=knActualNativeOriginalSliceCoordinateShape G y
    calc
      A₀=(1*A₀)*1:=by simp
      _=((L.transpose)⁻¹*L.transpose)*A₀*(L*L⁻¹):=by rw [Matrix.nonsing_inv_mul _ ht,Matrix.mul_nonsing_inv _ hl]
      _=(L.transpose)⁻¹*(L.transpose*A₀*L)*L⁻¹:=by simp only [Matrix.mul_assoc]
      _=0:=by rw [show L.transpose*A₀*L=0 from no,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨gs,lor,con⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart P.dom P.metric _ _ _ _ rot safe
  have sy(z:E):(G z).transpose=G z:=actual_registered_metric_symmetry P.metric U _ rot.gSymm (Real.pi/2) z
  have hd:0<(h x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y (con y inside) (lor y inside) (sy y) posG).1
  have second:secondCoord G v ((restMassTrueGraphNormal G)∘v) x=0:=by
    ext i k
    exact (kn_actual_the_second_form_of_the_actual_original_section_and_its_true_unit_normal_is_lapse_times_the_time_Christoffel_slot G 0 x (con y inside) (lor y inside) hd i k).trans (congrFun (congrFun realK i) k)
  have still:=(kn_actual_every_coefficient_of_the_true_canonical_rotating_metric_is_stationary_on_the_same_original_chart P.dom P.metric _ _ _ _ rot safe).2 y inside
  have sk:actualRecoveryCovectorJet h r x+(actualRecoveryCovectorJet h r x).transpose=0:=
    kn_actual_stationarity_and_the_computed_zero_second_form_make_the_full_actual_covariant_shift_jet_Killing G 0 x (con y inside) (lor y inside) (Eventually.of_forall sy)
      (fun a b=>((gs a b).contDiffAt (P.dom_open.mem_nhds inside)).differentiableAt (by simp)) posG (fun i k=>still i.succ k.succ) second
  have eq(z:E)(hz:z∈P.dom):P.metric z=g z:=by
    change P.pullOriginal H.g z=restMassActualNativeSpacetimeTensorPull j H.g z
    rw [←show (fun z:E=>(P.read z).val)=j from funext read]
    exact kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns P H.g z hz
  have rg(z:E)(hz:z∈P.dom):G z=R z:=by
    change actualRankMetric (P.metric z) stationTime (actualRecoveryNativeGaugeFromOldMetric P.metric δ z) (δ z)=
      actualRankMetric (g z) stationTime (actualRecoveryNativeGaugeFromOldMetric g δ z) (δ z)
    unfold actualRecoveryNativeGaugeFromOldMetric
    rw [eq z hz]
  have getarget:x∈e.target:=e.map_source (C.memSource q)
  have localRead:∀ᶠ z in 𝓝 x,C.metric q z=h z ∧ ξ z=r z:=by
    filter_upwards [e.open_target.mem_nhds getarget,(rest_time_written_slice_hasFDerivAt 0 x).continuousAt.eventually (P.dom_open.mem_nhds inside)] with z hz hp
    have good:1+g (v z) 0 0≠0:=by rw [←eq (v z) hp];exact (safe _ hp).ne'
    obtain ⟨metric,field⟩:=kn_actual_the_original_section_itself_measures_the_true_transformed_four_metric_spatial_restriction_and_covariant_shift_on_whole_registered_open_charts H D σ sec C q z ss ei hz good
    have mm:restMassPhysicalSpatialBlock R (v z)=restMassPhysicalSpatialBlock G (v z):=congrArg (fun m:FourMatrix=>fun i k:Ix3=>m i.succ k.succ) (rg (v z) hp).symm
    refine ⟨(cm z hz).trans (metric.trans mm),field.trans ?_⟩
    exact congrArg (fun m:FourMatrix=>fun i:Ix3=>m 0 i.succ) (rg (v z) hp).symm
  have same:J=actualRecoveryCovectorJet h r x:=same_covariant_one_form_derivative_of_equal_metric_and_field_germs (C.metric q) h ξ r x (localRead.mono (fun _ a=>a.1)) (localRead.mono (fun _ a=>a.2))
  exact ⟨kz,by rw [same];exact sk,P,read,inside,second⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_dirac_zero_at_its_own_orbit_event_alone_forces_the_true_full_horizontal_second_form_to_vanish_before_model_development_and_makes_the_first_jet_of_the_original_intrinsic_stationary_shift_skew_at_this_same_point
