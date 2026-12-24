import _native_ldh_flux_15.C30RSeatFluxActualSlot
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 5000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ActualRegisteredScalarValuesInTheSameChamber
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (θ:ℝ) (q:OrbitSpace H.flow H.outside) (S₀:ActualPairSlot) (K₀:M3) (Ef X db:V3) (β₀:ℝ):Prop:=
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let e:=C.chart q
  let α:=D.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
  let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
  ∃N:ActualAffinePhysicalBox H' pt,
    let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
    let U:=originalU Er
    let F₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*N.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
    let F:=actualRecoveryNativeOriginalComplexTensor s F₀ (actualOrientedDual D.orientation H.g F₀)
    let K:=N.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric N.metric (registeredAngleD U t)
    let G:=registeredAngleMetric N.metric U (fun _=>w) t
    let C₀:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    let Rv:=registeredAngleSecond U K (fun _=>w) t
    let y:=restTimeWrittenSlice 0 (e q)
    N.q=e q ∧ (∀z,(N.read z).val=s z) ∧ y∈N.dom ∧
      ActualOriginalRotationChart N.dom N.metric Er Φ F K ∧ (∀z∈N.dom,0<1+N.metric z 0 0) ∧
      C.metric q (e q)=restMassPhysicalSpatialBlock G y ∧
      KnActualAllPhysicalDiracRowsInTheSameTrueOriginalSource S₀ K₀ Ef X db β₀ ((1+N.metric y 0 0)/(2*registeredAngleD U t y)) G
        (readRealTwo (registeredAngleFirst U Φ F K (fun _=>w) t)) (readRealTwo Rv) C₀
        (knActualOriginalReducedSecondPotential Er) y ∧
      S₀.p= -(knActualOriginalReducedSecondPotential Er y).re ∧
      S₀.a=(Φ y/U y).re ∧ S₀.j=(Φ y/U y).im

def ActualRegisteredValuesAndFourRowsInTheSameChamber
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (θ:ℝ) (q:OrbitSpace H.flow H.outside) (S₀:ActualPairSlot) (K₀:M3) (Ef X db:V3) (β₀:ℝ):Prop:=
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let e:=C.chart q
  let α:=D.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
  let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
  ∃N:ActualAffinePhysicalBox H' pt,
    let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
    let U:=originalU Er
    let F₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*N.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
    let F:=actualRecoveryNativeOriginalComplexTensor s F₀ (actualOrientedDual D.orientation H.g F₀)
    let K:=N.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric N.metric (registeredAngleD U t)
    let G:=registeredAngleMetric N.metric U (fun _=>w) t
    let C₀:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    let Rv:=registeredAngleSecond U K (fun _=>w) t
    let y:=restTimeWrittenSlice 0 (e q)
    N.q=e q ∧ (∀z,(N.read z).val=s z) ∧ y∈N.dom ∧
      ActualOriginalRotationChart N.dom N.metric Er Φ F K ∧ (∀z∈N.dom,0<1+N.metric z 0 0) ∧
      C.metric q (e q)=restMassPhysicalSpatialBlock G y ∧
      KnActualAllPhysicalDiracRowsInTheSameTrueOriginalSource S₀ K₀ Ef X db β₀ ((1+N.metric y 0 0)/(2*registeredAngleD U t y)) G
        (readRealTwo (registeredAngleFirst U Φ F K (fun _=>w) t)) (readRealTwo Rv) C₀
        (knActualOriginalReducedSecondPotential Er) y ∧
      S₀.p= -(knActualOriginalReducedSecondPotential Er y).re ∧
      S₀.a=(Φ y/U y).re ∧ S₀.j=(Φ y/U y).im ∧
      PaperFourRows (C.metric q) (e q) S₀ Ef X (fun ξ=>Er (restTimeWrittenSlice 0 ξ)) (fun ξ=>Φ (restTimeWrittenSlice 0 ξ))

theorem true_original_marked_field_components_and_four_correct_derivatives_share_the_same_chamber
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ) (q:OrbitSpace H.flow H.outside)
    (S₀:ActualPairSlot) (K₀:M3) (Ef X db:V3) (β₀:ℝ) (η:(u:M)→TVec u)
    (book:ActualRegisteredScalarValuesInTheSameChamber H D σ C θ q S₀ K₀ Ef X db β₀):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let κ:=fun z=>(σ z).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let l:=fun z=> -met (κ z) (η (κ z)) (D.a⁻¹ • H.T (κ z))
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀z,met (κ z) (η (κ z)) (η (κ z))= -1) →
    (∀z,∀u:TangentSpace CutModel z,met (κ z) (η (κ z)) (mfderiv CutModel STModel κ z u)=0) →
    (∀z,0<l z) → S₀.n=l q →
    (∀u:Tangent,u≠0→0<spinPhysicalQuadratic (C.metric q (e q)) u) →
    ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q S₀ K₀ Ef X db β₀ := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e κ met l ss ec ei unit orth lp nslot pos
  obtain ⟨N,nq,read,inside,rot,safe,metric,sl,sp,sa,sj⟩:=book
  refine ⟨N,nq,read,inside,rot,safe,metric,sl,sp,sa,sj,?_⟩
  let α:=D.a⁻¹
  let src:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
  let Er:=knActualRawPhysicalMarkedErnst H D ∘ src
  let U:=originalU Er
  let F₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*N.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
  let F:=actualRecoveryNativeOriginalComplexTensor src F₀ (actualOrientedDual D.orientation H.g F₀)
  let K:=N.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
  let t:=Real.pi/2
  let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric N.metric (registeredAngleD U t)
  let G:=registeredAngleMetric N.metric U w t
  let y:=restTimeWrittenSlice 0 (e q)
  let J:=knActualNativeHorizontalSpinTetrad G y
  let F₁:=readRealTwo (registeredAngleFirst U Φ F K w t)
  let F₂:=readRealTwo (registeredAngleSecond U K w t)
  let L:=actualRecoveryNativeSpatialFrameBlock J
  have metric₀:C.metric q (e q)=restMassPhysicalSpatialBlock G y:=metric
  have po:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v:=by rwa [←metric₀]
  have native:=(kn_actual_one_given_raw_positive_Ernst_room_on_the_real_section_reads_its_actual_normal_Killing_lapse_and_mean_curvature_in_the_same_marked_chart H D σ sec η e ss ec ei unit orth lp _ N read Φ F K rot safe _ (e.map_source (C.memSource q)) inside po).1
  have nr:restMassTrueGraphLapse G y=S₀.n:=by
    change restMassTrueGraphLapse G y=l (e.symm (e q)) at native
    rw [e.left_inv (C.memSource q)] at native
    exact native.trans nslot.symm
  obtain ⟨_,_,_,_,_,_,er,xr,_,e1,b1,b2,_,_,_⟩:=sl
  change Ef=actualPairElectricWritten F₂ y J at er
  change X=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp at xr
  change S₀.E₁=actualPairElectricWritten F₁ y J at e1
  change S₀.B₁=actualPairMagneticWritten G F₁ y J 1 at b1
  change S₀.magnetic=actualPairMagneticWritten G F₂ y J 1 at b2
  have rows:=native_geometric_overlap_supplies_all_four_physical_Maxwell_rows N.dom N.metric Er Φ F K rot safe (C.metric q) (e q)
    (restTimeWrittenSlice 0) restSpatialToSpaceTime (rest_time_written_slice_hasFDerivAt 0 (e q)) inside po
    (original_spatial_inclusion_maps_all_native_legs_to_the_actual_normal_tetrad (C.metric q) (e q) G y metric₀)
  let h:=C.metric q
  let z:=e q
  let p:=actualWeakErnstP (fun ξ=>Er (restTimeWrittenSlice 0 ξ))
  let a:=actualWeakErnstC (fun ξ=>Er (restTimeWrittenSlice 0 ξ)) (fun ξ=>Φ (restTimeWrittenSlice 0 ξ))
  let d:=fun F:SpaceModel→ℝ=>actualNativeFrameD h F z
  change d (fun ξ=>(p ξ).re)=S₀.n • Ef-cross3 X S₀.magnetic ∧ d (fun ξ=> -(p ξ).im)=(-S₀.n) • S₀.magnetic-cross3 X Ef ∧ d (fun ξ=>(a ξ).re)=(-S₀.n) • S₀.E₁+cross3 X S₀.B₁ ∧ d (fun ξ=>(a ξ).im)=(-S₀.n) • S₀.B₁-cross3 X S₀.E₁
  rw [←nr,er,xr,e1,b1,b2]
  exact rows

#print axioms true_original_marked_field_components_and_four_correct_derivatives_share_the_same_chamber
end
end EMClassification.Tod3.C30RSeatFlux
