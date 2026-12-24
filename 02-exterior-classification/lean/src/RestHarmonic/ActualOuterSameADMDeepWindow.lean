import integration_tod3.RestActualOuterFiniteEndWindow
import integration_tod3.RestActualAtlasSameOuterFlux
import integration_tod3.RestActualInnerLapseTruePointwiseCaccioppoli

/-! The outer finite-end Stokes packet is produced from the same
real original graph and its same physical ADM mass, with no
independent exterior current, arbitrary flux limit, or no-inner-end
hypothesis. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford SwitchedFlux Recovery ChartCovariance StationaryRicci
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem rest_mass_actual_same_ADM_outer_deep_exhaustion_is_produced
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [LocallyCompactSpace Y]
    (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (W : ∀ y,RestMassActualAtlasFoliationChart A N Q y)
    (hDim : Module.finrank ℝ SpaceTimeModel=4) (p : Y)
    (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (m : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 m))
    (B : RestMassOriginalPhysicalGraphFar C τ)
    (ReadMetric : ∀ y∈restActualExteriorOpen B.R,A.metric p y=B.h y)
    (ReadLapse : ∀ y∈restActualExteriorOpen B.R,N ((A.chart p).symm y)=B.N y)
    (endChart : restActualExteriorOpen B.R⊆(A.chart p).target)
    (closedTail : ∀ a>B.R,IsClosed {x : Y | x∈(A.chart p).source∧a≤‖A.chart p x‖}) :
    let D := restMassActualOriginalLapseJacobiDivergence A N Q W hDim
    ∃ φ : ℕ→Y→ℝ,∃ K : ℕ→Set Y,∃ f : ℕ→ℝ,∃ r : ℕ→ℝ,
      (∀ n,B.R<r n) ∧
      (∀ n,K n⊆{x : Y | x∈(A.chart p).source ∧ B.R<‖A.chart p x‖}) ∧
      (∀ n x,x∈(A.chart p).source→ r n≤‖A.chart p x‖→φ n x=0) ∧
      (∀ n,IsClosed (K n)) ∧ (∀ n x,x∉K n→φ n x=1) ∧
      (∀ n,restActualSpatialWrittenSmooth A (φ n)) ∧ (∀ n x,0≤φ n x ∧ φ n x≤1) ∧
      (∀ i j,i≤j→∀ x,φ i x≤φ j x) ∧ (∀ x,∃ n,φ n x=1) ∧
      (∀ n,Integrable (D.pairing (φ n)) A.volume) ∧
      (∀ n,(∫ x,D.pairing (φ n) x ∂A.volume)= -f n) ∧ Tendsto f atTop (𝓝 (4*Real.pi*m)) := by
  intro D
  let J := restMassWrittenAtlasDensityCurrent A N p
  have JC (i : Ix3) : ContinuousOn (J i) (restActualExteriorOpen B.R) := by
    let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    have DC : ContinuousOn (fun y=>D.vector p y i) (A.chart p).target :=
      ((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>P) (A.chart p).target).clm_apply
        (D.smooth p)).continuousOn
    exact ((A.chartDensity_continuousOn p).mul DC).mono endChart
  have F := rest_mass_lapse_atlas_outer_flux_is_fourPi_same_original_ADM A N p L tail m adm B
    ReadMetric ReadLapse
  exact rest_mass_actual_outer_flux_exhaustion_keeps_geometric_deep_tail D p smooth B.R
    (4*Real.pi*m) J JC endChart closedTail (fun _ _ _=>rfl) F

#print axioms rest_mass_actual_same_ADM_outer_deep_exhaustion_is_produced
end
end EMClassification.Tod3.RestHarmonic
