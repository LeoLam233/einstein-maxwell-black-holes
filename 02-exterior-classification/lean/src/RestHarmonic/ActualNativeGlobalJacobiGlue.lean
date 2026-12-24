import integration_tod3.RestActualNativeProductJacobiOverlap
import integration_tod3.RestActualAtlasFoliationJacobi

/-! Global native Jacobi data from the real local charts of one
stationary foliation. The common lapse and force are defined by one
native chart at each point and the physical overlap theorem proves
all their other reads, rather than prescribing compatibility. -/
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

theorem rest_mass_actual_global_native_Jacobi_data_glues_from_same_foliation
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
      (∀ p,(C p).τ=0 ∧ (C p).W.metric=(P p).metric ∧ (C p).W.normal=(P p).normal ∧ (C p).F=F p) ∧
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
  exact ⟨N,Q,C,fun _=>⟨rfl,rfl,rfl,rfl⟩,fun _=>rfl,fun _=>rfl,J.1,J.2.1,J.2.2.1⟩

#print axioms rest_mass_actual_global_native_Jacobi_data_glues_from_same_foliation
end
end EMClassification.Tod3.RestHarmonic
