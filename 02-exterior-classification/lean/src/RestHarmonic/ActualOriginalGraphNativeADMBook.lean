import integration_tod3.RestActualNativeJacobiSameADMPacket
import integration_tod3.RestActualMassFullyAttachedFiniteEnds

/-! Packet for the C30R original maximal section's positive mass
argument. It attaches one actual h atlas, one N/Q book and one ADM
sphere limit, all on the same original orbit manifold and graph. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

structure RestMassActualOneGraphNativeADMBook
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (u : OrbitSpace H.flow H.outside→ℝ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) where
  atlas : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)
  p : OrbitSpace H.flow H.outside
  chartEq : atlas.chart p=e
  N : OrbitSpace H.flow H.outside→ℝ
  Q : OrbitSpace H.flow H.outside→ℝ
  foliation : ∀ p,RestMassActualAtlasFoliationChart atlas N Q p
  nativeMetric : ∀ p,atlas.metric p=restMassActualNativeSpatialSectionPull
    (restMassActualOriginalGraphSection H τ D u ∘ (atlas.chart p).symm) H.g
  smoothCharts : letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (∀ p,ContMDiffOn CutModel NativeSpaceModel ∞ (atlas.chart p) (atlas.chart p).source) ∧
      ∀ p,ContMDiffOn NativeSpaceModel CutModel ∞ (atlas.chart p).symm (atlas.chart p).target
  Npositive : ∀ x,0<N x
  Qnonnegative : ∀ x,0≤Q x
  late : RestMassOriginalPhysicalGraphFar
    (restMassActualSameOriginalWholeStationaryShear H τ D D.cutRadius le_rfl).toPhysicalChart τ
  lateHeight : late.v=restMassActualOriginalGraphHarmonicHeight H τ D e u
  sameMetric : EqOn (atlas.metric p) late.h (restActualExteriorOpen late.R)
  sameLapse : EqOn (N ∘ (atlas.chart p).symm) late.N (restActualExteriorOpen late.R)
  endChart : restActualExteriorOpen late.R⊆(atlas.chart p).target
  closedTail : ∀ r>late.R,IsClosed {x|x∈(atlas.chart p).source ∧ r≤‖(atlas.chart p) x‖}
  flux : Tendsto (fun r=>restActualExteriorAngularFlux (restMassNativeLapseDensityCurrent late.h late.N) r)
    atTop (𝓝 (4*Real.pi*D.sameADMMass))

theorem rest_mass_actual_produce_one_graph_same_native_ADM_book
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (u : OrbitSpace H.flow H.outside→ℝ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (R : ℝ) (RP : D.productRadius≤R) (RD : D.cutRadius≤R) (eT : e.target={x|R<‖x‖})
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (T B : ℝ) (RT : R≤T) (B0 : 0≤B) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u →
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    let s := restMassActualOriginalGraphSection H τ D u
    (∀ q (w : TangentSpace CutModel q),w≠0→
      0<H.g (s q) (mfderiv CutModel STModel s q w) (mfderiv CutModel STModel s q w)) →
    (∀ e' : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      ContMDiffOn CutModel NativeSpaceModel ∞ e' e'.source →
      ContMDiffOn NativeSpaceModel CutModel ∞ e'.symm e'.target →
      restMassActualOriginalProductGraphMaximalOnChart D.product u e' D.a⁻¹) →
    let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
    (∀ x : SpaceModel,T<‖x‖ → ∀ i : Ix3,
      |normCutSpatialPartial v x i|≤B/‖x‖ ∧
        ∀ j : Ix3,|normCutSpatialPartial (fun y=>normCutSpatialPartial v y i) x j|≤B/‖x‖^2) →
    Nonempty (RestMassActualOneGraphNativeADMBook H τ D u e) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro uC eC eI
  let s := restMassActualOriginalGraphSection H τ D u
  let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
  change (∀ q (w : TangentSpace CutModel q),w≠0→
      0<H.g (s q) (mfderiv CutModel STModel s q w) (mfderiv CutModel STModel s q w)) →
    (∀ e' : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      ContMDiffOn CutModel NativeSpaceModel ∞ e' e'.source →
      ContMDiffOn NativeSpaceModel CutModel ∞ e'.symm e'.target →
      restMassActualOriginalProductGraphMaximalOnChart D.product u e' D.a⁻¹) →
    (∀ x : SpaceModel,T<‖x‖ → ∀ i : Ix3,
      |normCutSpatialPartial v x i|≤B/‖x‖ ∧
        ∀ j : Ix3,|normCutSpatialPartial (fun y=>normCutSpatialPartial v y i) x j|≤B/‖x‖^2) →
    Nonempty (RestMassActualOneGraphNativeADMBook H τ D u e)
  intro sp residual height
  have sC := rest_mass_actual_global_graph_section_is_smooth H τ D u uC
  have R0 := D.productRadiusPos.le.trans RP
  obtain ⟨y,hy⟩ := (actualFarSpatialTail_pathConnected R R0).nonempty
  let p := e.symm y
  have yt : y∈e.target := eT.symm ▸ hy
  have pS : p∈e.source := e.map_target yt
  obtain ⟨A,Ae,h,AC,AI,_⟩ := rest_mass_actual_native_metric_atlas_registers_prescribed_far_chart
    s sC H.g H.g_smooth H.norm_original_g_is_symmetric_at_physical_tangents sp p e pS eC eI
  obtain ⟨N,Q,K,tag,_,np,qp⟩ := rest_mass_actual_produce_global_Jacobi_on_one_true_original_graph
    D.product u D.a⁻¹ (inv_ne_zero D.a0.ne') uC D.productSmooth D.productInverseSmooth D.flow
    A AC AI (fun q=>residual (A.chart q) (AC q) (AI q)) sp (fun q _ hx=>congrFun (h q) _)
  have eT' : (A.chart p).target={x|R<‖x‖} := Ae ▸ eT
  have cut' : ∀ y∈(A.chart p).target,(D.product (0,(A.chart p).symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y) := by
    rw [Ae]
    exact cut
  have vis : restMassActualOriginalGraphHarmonicHeight H τ D (A.chart p) u=v := by
    rw [Ae]
  obtain ⟨W,Wt,Wv,Wh,WN,WE,Wcl,Wflux⟩ :=
    rest_mass_actual_global_Jacobi_uses_the_same_ADM_outer_packet H τ D u A p N Q (K p) (tag p).1
      R RP RD eT' cut' T B RT B0 uC (AI p) (tag p).2.1
      (fun x hx i=>by rw [vis]; exact height x hx i)
  exact ⟨{
    atlas := A
    p := p
    chartEq := Ae
    N := N
    Q := Q
    foliation := K
    nativeMetric := h
    smoothCharts := ⟨AC,AI⟩
    Npositive := np
    Qnonnegative := qp
    late := W
    lateHeight := Wv.trans vis
    sameMetric := Wh
    sameLapse := WN
    endChart := WE
    closedTail := Wcl
    flux := Wflux }⟩

#print axioms rest_mass_actual_produce_one_graph_same_native_ADM_book
end
end EMClassification.Tod3.RestHarmonic
