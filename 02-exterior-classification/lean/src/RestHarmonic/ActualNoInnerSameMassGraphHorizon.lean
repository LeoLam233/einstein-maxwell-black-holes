import integration_tod3.RestActualZeroMassPhysicalClockChart
import integration_tod3.RestActualNoInnerTailSameGraphRigidity
import integration_tod3.RestActualOriginalFarSpeedCoefficients
import integration_tod3.RestActualMassSameGraphCaccioppoliClosure

/-! The original lack of inner ends is tested on a single
maximal graph, one ADM limit, and the very same ambient horizon.
The zero-lapse alternative is derived, not postulated for a
new auxiliary geometry. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory StationaryRicci ChartCovariance Tod4 SpinClifford Recovery RestNewton Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Y]

structure RestMassActualStationaryGraphWindow
    {A : ActualSpatialMetricAtlas Y} {N Q : Y→ℝ} {p : Y}
    (C : RestMassActualAtlasFoliationChart A N Q p) (G : Cov2) (τ : SpaceTimeModel→ℝ) where
  U : Set SpaceTimeModel
  f : SpaceTimeModel→SpaceTimeModel
  Uo : IsOpen U
  physical : EqOn G (actualCoordinatePull f C.W.metric) U
  maps : MapsTo f U C.U
  smooth : ∀ x∈U,ContDiffAt ℝ 2 f x
  rank : ∀ x∈U,IsUnit (actualChartJacobian f x).det
  clock : EqOn τ (fun x=>f x 0) U
  written : MapsTo restActualGraphProjection C.U (A.chart p).target
  stationary : ∀ z∈C.U,C.W.metric z=C.W.metric (restTimeWrittenSlice C.τ (restActualGraphProjection z))
  lapse : C.W.lapse=restMassTrueGraphLapse C.W.metric
  normal : C.W.normal=restMassTrueGraphNormal C.W.metric

def RestMassActualStationaryGraphWindow.afterZeroMass
    {A : ActualSpatialMetricAtlas Y} {N Q : Y→ℝ} {p : Y}
    {C : RestMassActualAtlasFoliationChart A N Q p} {G : Cov2} {τ : SpaceTimeModel→ℝ}
    (W : RestMassActualStationaryGraphWindow C G τ)
    (d : Module.finrank ℝ SpaceTimeModel=4) (n1 : ∀ x,N x=1) (q0 : ∀ x,Q x=0) :
    RestActualAdaptedParallelUnitLapseChart G τ :=
  C.ambientParallelChartFromZeroMass d n1 q0 W.written W.stationary W.lapse W.normal
    G τ W.U W.f W.Uo W.physical W.maps W.smooth W.rank W.clock

theorem rest_mass_actual_no_inner_from_same_mass_graph_horizon
    [PreconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [NormalSpace Y]
    [SigmaCompactSpace Y] [LocallyCompactSpace Y]
    (H : ClassificationInput (M:=M) (S:=S)) (A : ActualSpatialMetricAtlas Y)
    (B : RestActualSpatialClosedOrientedTwo A) (p : Y)
    (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    (chartInverse : ∀ q,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart q).symm (A.chart q).target)
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S0 : ℝ}
    (L : RestActualCriticalPhysicalData C τ S0)
    (tail : ∀ x : SpaceModel,S0<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M0 : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M0))
    (endChart : restActualExteriorOpen S0⊆(A.chart p).target)
    (tailClosed : ∀ r>S0,IsClosed {x : Y | x∈(A.chart p).source∧r≤‖A.chart p x‖})
    (noInner : ∀ r>S0,IsCompact {x : Y | ¬ (x∈(A.chart p).source∧r<‖A.chart p x‖)})
    (sameKomar : let K := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
      ∀ y∈restActualExteriorOpen S0,B.sign p y=C.orientation ∧
        ∀ i j : Ix3,B.form p y i j=K (restTimeWrittenSlice τ y) i.succ j.succ)
    (N Q : Y→ℝ) (Cgraph : ∀ q,RestMassActualAtlasFoliationChart A N Q q)
    (W : RestMassOriginalPhysicalGraphFar C τ)
    (sameH : ∀ y∈restActualExteriorOpen W.R,A.metric p y=W.h y)
    (sameN : ∀ y∈restActualExteriorOpen W.R,N ((A.chart p).symm y)=W.N y)
    (n : GraphUnitSphere)
    (clock radial : M→ℝ) (radC : ContinuousOn radial H.outside)
    (proper : ∀ a c d : ℝ,IsCompact (H.outside∩{y | |clock y-a|≤c ∧ radial y≤d}))
    (localClock : ∀ a z,z∈((extChartAt STModel a).target∩(extChartAt STModel a).symm ⁻¹' H.outside)→
      ∃ (q : Y) (G : RestMassActualStationaryGraphWindow (Cgraph q) (coordTensor H.g a)
        (clock ∘ (extChartAt STModel a).symm)),z∈G.U)
    (localTail : ∀ R≥W.R,∃ R',∀ a z,
      z∈((extChartAt STModel a).target∩(extChartAt STModel a).symm ⁻¹' H.outside)→
      R'<radial ((extChartAt STModel a).symm z)→
      ∃ G : RestMassActualStationaryGraphWindow (Cgraph p) (coordTensor H.g a)
        (clock ∘ (extChartAt STModel a).symm),
      z∈G.U ∧
      let x := restActualGraphProjection (G.f z)
      R<‖x‖ ∧ x≠0 ∧ DifferentiableAt ℝ W.v x ∧
      EqOn (radial ∘ (extChartAt STModel a).symm) (fun y=>‖restActualGraphProjection (G.f y)‖) G.U ∧
      C.metric (restActualGraphTimeShear W.v (G.f z))=C.metric (restTimeWrittenSlice τ x) ∧
      (Cgraph p).W.metric (G.f z)=actualCoordinatePull (restActualGraphTimeShear W.v) C.metric (G.f z) ∧
      restMassPhysicalSpatialBlock (Cgraph p).W.metric (G.f z)=W.h x) :
    False := by
  have dim : Module.finrank ℝ SpaceTimeModel=4 := finrank_euclideanSpace_fin
  have J := rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q Cgraph dim
  have pos := rest_mass_actual_original_atlas_metric_positive_produced A N Q Cgraph
  obtain ⟨_,N1,Q0⟩ := rest_mass_original_no_inner_harmonic_tail_same_graph_zero_mass_and_lapse_rigidity
    A B p smooth chartInverse L tail M0 adm endChart tailClosed noInner sameKomar
    N Q J.1 (rest_mass_actual_original_atlas_lapse_force_continuous A N Q Cgraph dim) J.2.1 J.2.2.1
    (fun p y hy=>(Cgraph p).actual_induced_metric_symmetric y hy)
    pos (fun p y hy=>(Cgraph p).native_original_Jacobi y hy) W sameH sameN n
  obtain ⟨R,RW,mix⟩ := rest_mass_actual_original_graph_far_speed_coefficients L W
  obtain ⟨R',read⟩ := localTail R RW
  apply rest_mass_actual_original_horizon_forbids_no_inner_parallel_graph H clock radial R' (1/2) (12*W.wBound)
    (by norm_num) proper radC
  · intro a z hz
    obtain ⟨q,G,hG⟩ := localClock a z hz
    exact ⟨G.afterZeroMass dim N1 Q0,hG⟩
  · intro a z hz far
    obtain ⟨G,hG,hx,x0,dv,r,pull,met,ind⟩ := read a z hz far
    let W₀ := G.afterZeroMass dim N1 Q0
    have s := mix _ hx (Cgraph p).W (G.f z) (G.maps hG) rfl dv pull met ind (W₀.lapseOne _ (G.maps hG))
    exact ⟨W₀,hG,x0,r,s.1,s.2⟩

#print axioms RestMassActualStationaryGraphWindow.afterZeroMass
#print axioms rest_mass_actual_no_inner_from_same_mass_graph_horizon
end
end EMClassification.Tod3.RestHarmonic
