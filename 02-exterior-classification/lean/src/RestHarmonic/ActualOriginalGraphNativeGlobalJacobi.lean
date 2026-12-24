import integration_tod3.RestActualNativeLocalMaximalProduction
import integration_tod3.RestActualNativeGlobalJacobiGlue

/-! One actual stationary graph, its original native maximal-flux
equation and its true induced metric produce the actual global
Jacobi force. Every member of the atlas comes from the same graph. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

def restMassActualOriginalProductGraphMaximalOnChart
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ)
    (e : OpenPartialHomeomorph Y SpaceModel) (c : ℝ) : Prop :=
  let s := fun z=>(restMassActualProductChartRead W e c z).val
  let g := restMassActualNativeSpacetimeTensorPull s H.g
  let v := fun y=>c⁻¹*u (e.symm y)
  let ψ := restActualGraphTimeShear v
  ∀ x∈e.target,
    (∑ i : Ix3,normCutSpatialPartial (fun y=>stationaryGraphSpatialFlux g
      (restMassActualOriginalWrittenSlope v) (ψ (restTimeWrittenSlice 0 y)) i) x i)=0

theorem rest_mass_actual_produce_global_Jacobi_on_one_true_original_graph
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ) (c : ℝ) (c0 : c≠0)
    (uC : ContMDiff CutModel RModel ∞ u)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (WI : ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (flow : ∀ t q,(W (t,q)).val=H.flow.eval t (W (0,q)).val)
    (A : ActualSpatialMetricAtlas Y)
    (aC : ∀ p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (aI : ∀ p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (residual : ∀ p,restMassActualOriginalProductGraphMaximalOnChart W u (A.chart p) c) :
    let s := fun q=>(W (u q,q)).val
    let S := restMassActualOriginalGraphGlobalProduct W u
    (∀ q (a : TangentSpace CutModel q),a≠0→
      0<H.g (s q) (mfderiv CutModel STModel s q a) (mfderiv CutModel STModel s q a)) →
    (∀ p,EqOn (A.metric p) (restMassActualNativeSpatialSectionPull (s ∘ (A.chart p).symm) H.g)
      (A.chart p).target) →
    ∃ (N Q : Y→ℝ) (C : ∀ p,RestMassActualAtlasFoliationChart A N Q p),
      (∀ p,(C p).τ=0 ∧
        EqOn (C p).W.metric (restMassActualNativeSpacetimeTensorPull
          (fun x=>(restMassActualProductChartRead S (A.chart p) c x).val) H.g)
          (restActualGraphProjection ⁻¹' (A.chart p).target) ∧
        EqOn (C p).F (restMassActualNativeSpacetimeTensorPull
          (fun x=>(restMassActualProductChartRead S (A.chart p) c x).val) H.F)
          (restActualGraphProjection ⁻¹' (A.chart p).target) ∧
        (C p).W.normal=restMassTrueGraphNormal (C p).W.metric) ∧
      restActualSpatialWrittenSmooth A N ∧ (∀ p,0<N p) ∧ (∀ p,0≤Q p) := by
  let s := fun q=>(W (u q,q)).val
  let S := restMassActualOriginalGraphGlobalProduct W u
  change (∀ q (a : TangentSpace CutModel q),a≠0→
      0<H.g (s q) (mfderiv CutModel STModel s q a) (mfderiv CutModel STModel s q a)) →
    (∀ p,EqOn (A.metric p) (restMassActualNativeSpatialSectionPull (s ∘ (A.chart p).symm) H.g)
      (A.chart p).target) →
    ∃ (N Q : Y→ℝ) (C : ∀ p,RestMassActualAtlasFoliationChart A N Q p),
      (∀ p,(C p).τ=0 ∧
        EqOn (C p).W.metric (restMassActualNativeSpacetimeTensorPull
          (fun x=>(restMassActualProductChartRead S (A.chart p) c x).val) H.g)
          (restActualGraphProjection ⁻¹' (A.chart p).target) ∧
        EqOn (C p).F (restMassActualNativeSpacetimeTensorPull
          (fun x=>(restMassActualProductChartRead S (A.chart p) c x).val) H.F)
          (restActualGraphProjection ⁻¹' (A.chart p).target) ∧
        (C p).W.normal=restMassTrueGraphNormal (C p).W.metric) ∧
      restActualSpatialWrittenSmooth A N ∧ (∀ p,0<N p) ∧ (∀ p,0≤Q p)
  intro sp h
  let U := fun p=>restActualGraphProjection ⁻¹' (A.chart p).target
  let r := fun p : Y=>fun z=>(restMassActualProductChartRead W (A.chart p) c z).val
  let a := fun p : Y=>fun z=>(restMassActualProductChartRead S (A.chart p) c z).val
  let g := fun p=>restMassActualNativeSpacetimeTensorPull (r p) H.g
  let F₀ := fun p=>restMassActualNativeSpacetimeTensorPull (r p) H.F
  let v := fun p : Y=>fun x=>c⁻¹*u ((A.chart p).symm x)
  let F := fun p=>actualCoordinatePull (restActualGraphTimeShear (v p)) (F₀ p)
  have each (p : Y) : ∃ P : RestActualOriginalMaximalFoliation (U p),
      P.metric=actualCoordinatePull (restActualGraphTimeShear (v p)) (g p) ∧
      P.lapse=restMassTrueGraphLapse P.metric ∧ P.normal=restMassTrueGraphNormal P.metric ∧
      (∀ z∈U p,EinsteinMaxwellAt P.metric (F p) z) ∧
      EqOn P.metric (restMassActualNativeSpacetimeTensorPull (a p) H.g) (U p) ∧
      EqOn (F p) (restMassActualNativeSpacetimeTensorPull (a p) H.F) (U p) ∧
      EqOn (P.spatialMetric 0) (restMassActualNativeSpatialSectionPull
        (s ∘ (A.chart p).symm) H.g) (A.chart p).target :=
    rest_mass_actual_native_graph_produces_true_local_maximal_foliation W u (A.chart p) c c0
      uC WC WI (aC p) (aI p) flow sp (residual p)
  choose P _ lapse normal phys metric fields hS using each
  obtain ⟨SC,SI⟩ := rest_mass_actual_original_graph_global_product_smooth_both_ways W u uC WC WI
  have fS : ∀ t p,(S (t,p)).val=H.flow.eval t (S (0,p)).val :=
    rest_mass_actual_graph_global_product_has_same_flow W u flow
  have alt (p : Y) (z : SpaceTimeModel) (hz : z∈U p) (i j : Ix4) :
      F p z i j= -F p z j i := by
    obtain ⟨_,_,_,_,sg,_,_⟩ := rest_mass_actual_any_true_product_orbit_chart_reads_original_electrovac
      S (A.chart p) c c0 SC SI (aC p) (aI p) fS
    have E := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j i) (sg z)
    have D₀ : F p z=restMassActualNativeSpacetimeTensorPull (a p) H.F z := fields p hz
    rw [D₀]
    exact E
  have hR (p : Y) : EqOn (A.metric p) ((P p).spatialMetric 0) (A.chart p).target :=
    fun x hx=>(h p hx).trans ((hS p hx).symm)
  obtain ⟨N,Q,C,tag,_,_,nS,n0,q0⟩ :=
    rest_mass_actual_global_native_Jacobi_data_glues_from_same_foliation S c SC A aC aI
      P F metric lapse normal hR phys alt
  refine ⟨N,Q,C,?_,nS,n0,q0⟩
  intro p
  obtain ⟨t,gR,nR,fr⟩ := tag p
  refine ⟨t,?_ ,?_ ,?_⟩
  · rw [gR]
    exact metric p
  · rw [fr]
    exact fields p
  · rw [gR,nR]
    exact normal p

#print axioms rest_mass_actual_produce_global_Jacobi_on_one_true_original_graph
end
end EMClassification.Tod3.RestHarmonic
