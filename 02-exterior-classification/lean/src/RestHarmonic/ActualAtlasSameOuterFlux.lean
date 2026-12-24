import integration_tod3.RestActualOneEndLapseEnergy
import integration_tod3.RestActualSameGraphLapseOuterFlux

/-! The actual atlas lapse current agrees with the actual written
outer graph current precisely on the common physical end. Its
spherical limit is therefore the same ADM mass, without requiring
that the written chart be restricted to the eventual radial tail. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery ChartCovariance StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def restMassWrittenAtlasDensityCurrent {Y : Type*} [TopologicalSpace Y]
    (A : ActualSpatialMetricAtlas Y) (N : Y→ℝ) (p : Y) (i : Ix3) (y : SpaceModel) : ℝ :=
  actualHorizontalChartDensity (A.metric p) y*restMassActualAtlasLapseCurrent A N p y i

theorem rest_mass_atlas_current_reads_same_actual_written_lapse
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y) (N : Y→ℝ) (p : Y)
    (h : SpatialCov2) (n : SpaceModel→ℝ) (R : ℝ)
    (H : ∀ y∈restActualExteriorOpen R,A.metric p y=h y)
    (E : ∀ y∈restActualExteriorOpen R,N ((A.chart p).symm y)=n y)
    (y : SpaceModel) (hy : y∈restActualExteriorOpen R) (i : Ix3) :
    restMassWrittenAtlasDensityCurrent A N p i y=restMassNativeLapseDensityCurrent h n i y := by
  have G : (N ∘ (A.chart p).symm)=ᶠ[𝓝 y] n :=
    ((rest_actual_exterior_isOpen R).eventually_mem hy).mono (fun z hz=>E z hz)
  change actualHorizontalChartDensity (A.metric p) y*
      (N ((A.chart p).symm y)*restMassNativeGradient (A.metric p) (N ∘ (A.chart p).symm) y i)=
    actualHorizontalChartDensity h y*(n y*restMassNativeGradient h n y i)
  rw [E y hy]
  have vol : actualHorizontalChartDensity (A.metric p) y=actualHorizontalChartDensity h y := by
    unfold actualHorizontalChartDensity
    rw [H y hy]
  rw [vol]
  unfold restMassNativeGradient normCutSpatialPartial
  rw [H y hy,G.fderiv_eq]

theorem rest_mass_actual_spherical_flux_respects_eventual_end_chart
    (J K : Ix3→SpaceModel→ℝ) (R : ℝ)
    (E : ∀ y∈restActualExteriorOpen R,∀ i,J i y=K i y) :
    restActualExteriorAngularFlux J=ᶠ[atTop] restActualExteriorAngularFlux K := by
  filter_upwards [eventually_gt_atTop R,eventually_gt_atTop (0:ℝ)] with r ra r0
  unfold restActualExteriorAngularFlux
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro n
  let y := actualMPGreenSpherePoint (0:SpaceModel) r n
  have Rr := actual_MP_sphere_ray_dist (0:SpaceModel) r n
  rw [dist_zero_right,abs_of_pos r0] at Rr
  have Y : y∈restActualExteriorOpen R := by
    change R<‖y‖
    rw [show ‖y‖=r from Rr]
    exact ra
  unfold actualMPNormalSphereRead
  congr 1
  exact Finset.sum_congr rfl (fun i _=>congrArg (fun w : ℝ=>w*n.val i) (E y Y i))

theorem rest_mass_lapse_atlas_outer_flux_is_fourPi_same_original_ADM
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y) (N : Y→ℝ) (p : Y)
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (B : RestMassOriginalPhysicalGraphFar C τ)
    (H : ∀ y∈restActualExteriorOpen B.R,A.metric p y=B.h y)
    (E : ∀ y∈restActualExteriorOpen B.R,N ((A.chart p).symm y)=B.N y) :
    Tendsto (restActualExteriorAngularFlux (restMassWrittenAtlasDensityCurrent A N p))
      atTop (𝓝 (4*Real.pi*M)) := by
  have F := rest_mass_one_true_graph_actual_outer_flux_is_same_ADM L tail M adm B
  exact F.congr' (rest_mass_actual_spherical_flux_respects_eventual_end_chart
    (restMassWrittenAtlasDensityCurrent A N p) (restMassNativeLapseDensityCurrent B.h B.N) B.R
    (fun y hy i=>rest_mass_atlas_current_reads_same_actual_written_lapse A N p B.h B.N B.R H E y hy i)).symm

#print axioms rest_mass_atlas_current_reads_same_actual_written_lapse
#print axioms rest_mass_actual_spherical_flux_respects_eventual_end_chart
#print axioms rest_mass_lapse_atlas_outer_flux_is_fourPi_same_original_ADM
end
end EMClassification.Tod3.RestHarmonic
