import integration_tod3.RestActualNativeProductJacobiOverlap
import integration_tod3.RestActualOriginalGraphNativeGlobalJacobi

/-! Enhanced original Jacobi receipt: preserve the whole physical domains, the original covariant fields and both normal and lapse on the chart, rather than returning just the slice equation. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem rest_mass_actual_global_Jacobi_glue_preserves_native_domains
    (W : ℝ×Y≃H.actualOutsideOpen) (c : ℝ)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (A : ActualSpatialMetricAtlas Y)
    (aC : ∀ p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (aI : ∀ p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (P : ∀ p : Y,RestActualOriginalMaximalFoliation (restActualGraphProjection ⁻¹' (A.chart p).target))
    (F : Y→Cov2)
    (metric : ∀ p,EqOn (P p).metric (restMassActualNativeSpacetimeTensorPull
      (fun x=>(restMassActualProductChartRead W (A.chart p) c x).val) H.g)
      (restActualGraphProjection ⁻¹' (A.chart p).target))
    (lapse : ∀ p,(P p).lapse=restMassTrueGraphLapse (P p).metric)
    (normal : ∀ p,(P p).normal=restMassTrueGraphNormal (P p).metric)
    (h : ∀ p,EqOn (A.metric p) ((P p).spatialMetric 0) (A.chart p).target)
    (phys : ∀ p z,z∈restActualGraphProjection ⁻¹' (A.chart p).target→EinsteinMaxwellAt (P p).metric (F p) z)
    (alt : ∀ p z,z∈restActualGraphProjection ⁻¹' (A.chart p).target→∀ i j,F p z i j= -F p z j i) :
    ∃ (N Q : Y→ℝ) (C : ∀ p,RestMassActualAtlasFoliationChart A N Q p),
      (∀ p,(C p).U=restActualGraphProjection ⁻¹' (A.chart p).target ∧
        (C p).τ=0 ∧ (C p).W.metric=(P p).metric ∧ (C p).W.lapse=(P p).lapse ∧
        (C p).W.normal=(P p).normal ∧ (C p).F=F p) ∧
      (∀ p,N p=(P p).lapse (restTimeWrittenSlice 0 ((A.chart p) p))) ∧
      (∀ p,Q p=chartVectorDivergence (P p).metric (P p).acceleration (restTimeWrittenSlice 0 ((A.chart p) p))) ∧
      restActualSpatialWrittenSmooth A N ∧ (∀ p,0<N p) ∧ (∀ p,0≤Q p) := by
  let z₀ := fun p : Y=>restTimeWrittenSlice 0 ((A.chart p) p)
  let N := fun p=> (P p).lapse (z₀ p)
  let Q := fun p=> chartVectorDivergence (P p).metric (P p).acceleration (z₀ p)
  have S (p : Y) (x : SpaceModel) (hx : x∈(A.chart p).target) :
      restTimeWrittenSlice 0 x∈restActualGraphProjection ⁻¹' (A.chart p).target := by
    change restActualGraphProjection (restTimeWrittenSlice 0 x)∈(A.chart p).target
    rwa [rest_actual_graph_projection_slice]
  have pair (p : Y) (x : SpaceModel) (hx : x∈(A.chart p).target) :
      let q := (A.chart p).symm x
      N q=(P p).lapse (restTimeWrittenSlice 0 x) ∧
        Q q=chartVectorDivergence (P p).metric (P p).acceleration (restTimeWrittenSlice 0 x) := by
    let a := A.chart p
    let q := a.symm x
    let b := A.chart q
    let z := restTimeWrittenSlice 0 x
    have qS : q∈b.source := A.memSource q
    have zD : z∈restMassActualNativeProductRechartDomain a b := by
      change restActualGraphProjection (restTimeWrittenSlice 0 x)∈a.target∩a.symm ⁻¹' b.source
      rw [rest_actual_graph_projection_slice]
      exact ⟨hx,qS⟩
    have R := rest_mass_actual_one_product_foliation_lapse_and_Jacobi_source_agree W a b c WC
      (aI p) (aC q) (aI q) (P p) (P q) (metric p) (metric q) (lapse p) (lapse q)
      (normal p) (normal q) z zD
    have JA : restMassActualNativeProductRechart a b z=z₀ q := by
      unfold restMassActualNativeProductRechart z
      rw [(rest_time_written_slice_reads _ _ (0:Ix3)).1,rest_actual_graph_projection_slice]
    change (P q).lapse (restMassActualNativeProductRechart a b z)=(P p).lapse z ∧
      chartVectorDivergence (P q).metric (P q).acceleration (restMassActualNativeProductRechart a b z)=
        chartVectorDivergence (P p).metric (P p).acceleration z at R
    rw [JA] at R
    exact R
  let C (p : Y) : RestMassActualAtlasFoliationChart A N Q p := {
    U := restActualGraphProjection ⁻¹' (A.chart p).target
    W := P p
    τ := 0
    F := F p
    along := fun _ hx=>S p _ hx
    hReads := h p
    nReads := fun x hx=>(pair p x hx).1
    qReads := fun x hx=>(pair p x hx).2
    phys := fun x hx=>phys p _ (S p x hx)
    skew := fun x hx=>alt p _ (S p x hx) }
  have J := rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q C
    (finrank_euclideanSpace_fin : Module.finrank ℝ SpaceTimeModel=4)
  exact ⟨N,Q,C,fun _=>⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _=>rfl,fun _=>rfl,J.1,J.2.1,J.2.2.1⟩

#print axioms rest_mass_actual_global_Jacobi_glue_preserves_native_domains


set_option maxHeartbeats 4600000

theorem rest_mass_actual_produce_full_physical_windows_on_one_true_original_graph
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
        (C p).W.normal=restMassTrueGraphNormal (C p).W.metric ∧
        (C p).U=restActualGraphProjection ⁻¹' (A.chart p).target ∧
        (C p).W.lapse=restMassTrueGraphLapse (C p).W.metric) ∧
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
        (C p).W.normal=restMassTrueGraphNormal (C p).W.metric ∧
        (C p).U=restActualGraphProjection ⁻¹' (A.chart p).target ∧
        (C p).W.lapse=restMassTrueGraphLapse (C p).W.metric) ∧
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
    rest_mass_actual_global_Jacobi_glue_preserves_native_domains S c SC A aC aI
      P F metric lapse normal hR phys alt
  refine ⟨N,Q,C,?_,nS,n0,q0⟩
  intro p
  obtain ⟨dom,t,gR,lR,nR,fr⟩ := tag p
  refine ⟨t,?_ ,?_ ,?_,dom,?_⟩
  · rw [gR]
    exact metric p
  · rw [fr]
    exact fields p
  · rw [gR,nR]
    exact normal p
  · rw [gR,lR]
    exact lapse p

#print axioms rest_mass_actual_produce_full_physical_windows_on_one_true_original_graph
end
end EMClassification.Tod3.RestHarmonic
