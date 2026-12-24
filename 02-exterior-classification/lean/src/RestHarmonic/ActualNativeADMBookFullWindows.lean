import integration_tod3.RestActualOriginalGraphNativeADMBook
import integration_tod3.RestActualGlobalGraphPhysicalWindows

/-! Strengthen the same ADM book by retaining the complete original
physical charts furnished by its very construction. In particular the
subsequent zero-mass argument can use the *same* normalized physical
clock on the chosen graph and in arbitrary original ambient windows. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def RestMassActualOneGraphNativeADMBook.hasNativeWindows
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) : Prop :=
  let S := restMassActualOriginalGraphGlobalProduct D.product u
  ∀ p,let C := K.foliation p
    C.τ=0 ∧ EqOn C.W.metric
      (restMassActualNativeSpacetimeTensorPull
        (fun x=>(restMassActualProductChartRead S (K.atlas.chart p) D.a⁻¹ x).val) H.g)
      (restActualGraphProjection ⁻¹' (K.atlas.chart p).target) ∧ EqOn C.F
      (restMassActualNativeSpacetimeTensorPull
        (fun x=>(restMassActualProductChartRead S (K.atlas.chart p) D.a⁻¹ x).val) H.F)
      (restActualGraphProjection ⁻¹' (K.atlas.chart p).target) ∧
      C.W.normal=restMassTrueGraphNormal C.W.metric ∧
      C.U=restActualGraphProjection ⁻¹' (K.atlas.chart p).target ∧
      C.W.lapse=restMassTrueGraphLapse C.W.metric

theorem rest_mass_actual_produce_one_graph_same_native_ADM_book_with_windows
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
    ∃ K : RestMassActualOneGraphNativeADMBook H τ D u e,K.hasNativeWindows := by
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
    ∃ K : RestMassActualOneGraphNativeADMBook H τ D u e,K.hasNativeWindows
  intro sp residual height
  have sC := rest_mass_actual_global_graph_section_is_smooth H τ D u uC
  have R0 := D.productRadiusPos.le.trans RP
  obtain ⟨y,hy⟩ := (actualFarSpatialTail_pathConnected R R0).nonempty
  let p := e.symm y
  have yt : y∈e.target := eT.symm ▸ hy
  have pS : p∈e.source := e.map_target yt
  obtain ⟨A,Ae,h,AC,AI,_⟩ := rest_mass_actual_native_metric_atlas_registers_prescribed_far_chart
    s sC H.g H.g_smooth H.norm_original_g_is_symmetric_at_physical_tangents sp p e pS eC eI
  obtain ⟨N,Q,K,tag,_,np,qp⟩ := rest_mass_actual_produce_full_physical_windows_on_one_true_original_graph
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
  let Bk : RestMassActualOneGraphNativeADMBook H τ D u e := {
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
    flux := Wflux }
  exact ⟨Bk,tag⟩

#print axioms rest_mass_actual_produce_one_graph_same_native_ADM_book_with_windows
end
end EMClassification.Tod3.RestHarmonic
