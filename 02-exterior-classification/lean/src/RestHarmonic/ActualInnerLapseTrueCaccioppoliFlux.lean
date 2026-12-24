import integration_tod3.RestActualInnerLapseTruePointwiseCaccioppoli
import integration_tod3.RestActualInnerLapseCaccioppoliIntegral

/-! This is the physical signed inner flux estimate used in the
original positive-mass exhaustion. Both norm prices involve the
same lapse and the actual metric on the same cutoff supports.
Compact faces can pay the prices by linear vanishing of N; a
cylindrical end pays them by uniform decay of N on fixed bands. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function MeasureTheory Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem rest_mass_actual_inner_flux_controlled_without_normal_derivative_trace
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [T2Space Y] [SecondCountableTopology Y]
    [NormalSpace Y] [SigmaCompactSpace Y] [LocallyCompactSpace Y]
    [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (C : ∀ y,RestMassActualAtlasFoliationChart A N Q y)
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (compatible : ∀ φ : Y→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (η χ : Y→ℝ) (ηs : restActualSpatialWrittenSmooth A η)
    (ηK : HasCompactSupport (fun y=>η y*η y))
    (matchCut : ∀ x,η x=1 ∨ restMassActualAtlasCotangent A χ x=0) :
    let D := restMassActualOriginalLapseJacobiDivergence A N Q C hDim
    let E := fun x=>(η x)^2*D.divergence x
    let P := D.pairing (fun y=>η y*η y)
    let V := fun x=>(N x)^2*restMassActualAtlasCotangentNormSq A η x
    let W := fun x=>(N x)^2*restMassActualAtlasCotangentNormSq A χ x
    Integrable E A.volume → Integrable P A.volume → Integrable V A.volume →
      Integrable (D.pairing χ) A.volume → Integrable W A.volume →
    |∫ x,D.pairing χ x ∂A.volume|≤2*(∫ x,V x ∂A.volume)+(∫ x,W x ∂A.volume)/2 := by
  intro D E P V W EI PI VI QI WI
  have sqSmooth : restActualSpatialWrittenSmooth A (fun y=>η y*η y) :=
    fun p=>(ηs p).mul (ηs p)
  have T := D.native_global_compact_test compatible (fun y=>η y*η y) sqSmooth ηK
  have S : (∫ x,E x+P x ∂A.volume)=0 := by
    simpa only [E,P,pow_two] using T
  have Young (x : Y) : |P x|≤E x/2+2*V x :=
    (rest_mass_actual_inner_lapse_cutoff_pointwise_absorption A N Q C hDim η χ ηs x (matchCut x)).1
  have Flux (x : Y) : |D.pairing χ x|≤E x/2+W x/2 :=
    (rest_mass_actual_inner_lapse_cutoff_pointwise_absorption A N Q C hDim η χ ηs x (matchCut x)).2
  exact (rest_mass_inner_caccioppoli_absorb_signed_atlas_test A.volume E P V
    (D.pairing χ) W EI PI VI QI WI S Young Flux).2

#print axioms rest_mass_actual_inner_flux_controlled_without_normal_derivative_trace
end
end EMClassification.Tod3.RestHarmonic
