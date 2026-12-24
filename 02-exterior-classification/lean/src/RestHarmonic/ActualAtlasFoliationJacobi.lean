import integration_tod3.RestActualOriginalGraphLapseEquation
import integration_tod3.RestActualAtlasLapseEnergy

/-! The same local physical maximal-foliation certificate can be
consumed in each genuine chart of the original spatial atlas.
Germ changes of h and N do not change any derivative in the
lapse equation. The global force is the true ambient acceleration
divergence, not a newly imposed Jacobi source. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_native_lapse_Laplacian_same_open_germ
    (O : Set SpaceModel) (Oo : IsOpen O) (h k : SpatialCov2) (u v : SpaceModel→ℝ)
    (H : EqOn h k O) (N : EqOn u v O) (x : SpaceModel) (hx : x∈O) :
    restMassNativeLapseLaplacian h u x=restMassNativeLapseLaplacian k v x := by
  have eqU (z : SpaceModel) (hz : z∈O) : u=ᶠ[𝓝 z] v := (Oo.eventually_mem hz).mono N
  have Grad (z : SpaceModel) (hz : z∈O) : restMassNativeGradient h u z=restMassNativeGradient k v z := by
    funext i
    unfold restMassNativeGradient normCutSpatialPartial
    rw [H hz,(eqU z hz).fderiv_eq]
  have Hjet (a b : Ix3) :
      (fun z=>h z a b)=ᶠ[𝓝 x](fun z=>k z a b) :=
    (Oo.eventually_mem hx).mono (fun z hz=>congrArg (fun M : Matrix Ix3 Ix3 ℝ=>M a b) (H hz))
  have E (d : SpaceModel) : endMatrixDiff h x d=endMatrixDiff k x d := by
    ext a b
    change fderiv ℝ (fun z=>h z a b) x d=fderiv ℝ (fun z=>k z a b) x d
    rw [(Hjet a b).fderiv_eq]
  have G (a b : SpaceModel) : normCutIntrinsicGamma h x a b=normCutIntrinsicGamma k x a b := by
    unfold normCutIntrinsicGamma normCutKoszulCov
    simp only [H hx,E]
  have D (i : Ix3) : (fun z=>restMassNativeGradient h u z i)=ᶠ[𝓝 x]
      (fun z=>restMassNativeGradient k v z i) :=
    (Oo.eventually_mem hx).mono (fun z hz=>congrFun (Grad z hz) i)
  unfold restMassNativeLapseLaplacian actualHorizontalIntrinsicDivergence
  exact Finset.sum_congr rfl (fun i _=>by
    unfold normCutSpatialPartial
    rw [(D i).fderiv_eq,Grad x hx]
    simp only [G])

structure RestMassActualAtlasFoliationChart
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ) (p : Y) where
  U : Set SpaceTimeModel
  W : RestActualOriginalMaximalFoliation U
  τ : ℝ
  F : Cov2
  along : MapsTo (restTimeWrittenSlice τ) (A.chart p).target U
  hReads : EqOn (A.metric p) (W.spatialMetric τ) (A.chart p).target
  nReads : EqOn (N ∘ (A.chart p).symm) (W.spatialLapse τ) (A.chart p).target
  qReads : ∀ x∈(A.chart p).target,
    Q ((A.chart p).symm x)=chartVectorDivergence W.metric W.acceleration (restTimeWrittenSlice τ x)
  phys : ∀ x∈(A.chart p).target,EinsteinMaxwellAt W.metric F (restTimeWrittenSlice τ x)
  skew : ∀ x∈(A.chart p).target,∀ i j,F (restTimeWrittenSlice τ x) i j= -F (restTimeWrittenSlice τ x) j i

theorem RestMassActualAtlasFoliationChart.native_original_Jacobi
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y} {N Q : Y→ℝ} {p : Y}
    (C : RestMassActualAtlasFoliationChart A N Q p) (x : SpaceModel) (hx : x∈(A.chart p).target) :
    restMassNativeLapseLaplacian (A.metric p) (N ∘ (A.chart p).symm) x=
      Q ((A.chart p).symm x)*N ((A.chart p).symm x) := by
  have E := rest_mass_actual_native_lapse_Laplacian_same_open_germ (A.chart p).target
    (A.chart p).open_target _ _ _ _ C.hReads C.nReads x hx
  have J := C.W.spacetime_acceleration_divergence_reads_lapse C.τ x (C.along hx)
  have H : N ((A.chart p).symm x)=C.W.spatialLapse C.τ x := C.nReads hx
  rw [E,←J,←C.qReads x hx,←H]
  ring

theorem RestMassActualAtlasFoliationChart.same_force_nonnegative_and_F_zero_if_zero
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y} {N Q : Y→ℝ} {p : Y}
    (C : RestMassActualAtlasFoliationChart A N Q p)
    (hDim : Module.finrank ℝ SpaceTimeModel=4) (x : SpaceModel) (hx : x∈(A.chart p).target) :
    0≤Q ((A.chart p).symm x) ∧
      (Q ((A.chart p).symm x)=0→ C.F (restTimeWrittenSlice C.τ x)=0) := by
  let z := restTimeWrittenSlice C.τ x
  obtain ⟨e,en,eS,o⟩ := C.W.adapted z (C.along hx)
  let K : Matrix Ix3 Ix3 ℝ := Matrix.of (fun i j=>
    chartB C.W.metric z (chartCovariantVectorSlot C.W.metric C.W.normal z (e i.succ)) (e j.succ))
  have R : Q ((A.chart p).symm x)=restMassOriginalJacobiSource C.W.metric z e K :=
    (C.qReads x hx).trans (C.W.spacetime_raychaudhuri_zero_vorticity hDim z (C.along hx) e en eS o)
  have E := rest_mass_actual_Jacobi_source_nonnegative_and_zero C.W.metric C.F z e K (C.phys x hx) o
    (C.skew x hx)
  exact ⟨R.symm ▸ E.1,fun Z=>(E.2.mp (R.symm.trans Z)).2⟩

theorem rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (B : ∀ p,RestMassActualAtlasFoliationChart A N Q p)
    (hDim : Module.finrank ℝ SpaceTimeModel=4) :
    restActualSpatialWrittenSmooth A N ∧ (∀ x,0<N x) ∧ (∀ x,0≤Q x) ∧
      ∀ p x,x∈(A.chart p).target→ restMassNativeLapseLaplacian (A.metric p) (N ∘ (A.chart p).symm) x=
        Q ((A.chart p).symm x)*N ((A.chart p).symm x) := by
  have V (x : Y) : 0<N x ∧ 0≤Q x := by
    let t := A.chart x x
    have T := (A.chart x).map_source (A.memSource x)
    have N0 := (B x).W.lapsePos (restTimeWrittenSlice (B x).τ t) ((B x).along T)
    change 0<(B x).W.spatialLapse (B x).τ t at N0
    rw [←(B x).nReads T] at N0
    have Q0 := ((B x).same_force_nonnegative_and_F_zero_if_zero hDim t T).1
    change 0<N ((A.chart x).symm t) at N0
    rw [(A.chart x).left_inv (A.memSource x)] at N0 Q0
    exact ⟨N0,Q0⟩
  refine ⟨?_,fun x=>(V x).1,fun x=>(V x).2,fun p y hy=>(B p).native_original_Jacobi y hy⟩
  intro p
  exact ((((B p).W.spatial_written_smooth (B p).τ).1).mono (B p).along).congr (B p).nReads

#print axioms rest_mass_actual_native_lapse_Laplacian_same_open_germ
#print axioms RestMassActualAtlasFoliationChart.native_original_Jacobi
#print axioms RestMassActualAtlasFoliationChart.same_force_nonnegative_and_F_zero_if_zero
#print axioms rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts
end
end EMClassification.Tod3.RestHarmonic
