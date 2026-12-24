import integration_tod3.RestActualInnerLapseTrueCaccioppoliFlux
import integration_tod3.RestActualOneEndLapseEnergy

/-! The hypotheses for the one inner-end limit that enters the
actual Stokes completeness proof. The tube cutoff can be compact
and smooth while the end cutoff itself is constant off its
transition cover; only its actual signed gradient pairing needs
to be integrable. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem RestActualSpatialDivergenceField.pairing_has_compact_support_of_actual_cutoff
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (W : RestActualSpatialDivergenceField A) (φ : Y→ℝ) (φK : HasCompactSupport φ) :
    HasCompactSupport (W.pairing φ) := by
  apply φK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra off
  have Z : ∀ᶠ y in 𝓝 x,y∉tsupport φ := (isClosed_tsupport φ).isOpen_compl.mem_nhds off
  have R : φ=ᶠ[𝓝 x](fun _=>(0:ℝ)) := Z.mono (fun _ hy=>image_eq_zero_of_notMem_tsupport hy)
  exact hx (W.pairing_zero_of_locally_constant φ x 0 R)

theorem rest_mass_actual_inner_end_pairing_vanishes_from_true_cutoff_prices
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [T2Space Y] [SecondCountableTopology Y]
    [NormalSpace Y] [SigmaCompactSpace Y] [LocallyCompactSpace Y]
    [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (C : ∀ y,RestMassActualAtlasFoliationChart A N Q y)
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (compatible : ∀ φ : Y→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (η χ : ℕ→Y→ℝ)
    (ηs : ∀ n,restActualSpatialWrittenSmooth A (η n))
    (ηK : ∀ n,HasCompactSupport (fun x=>η n x*η n x))
    (matchCut : ∀ n x,η n x=1 ∨ restMassActualAtlasCotangent A (χ n) x=0) :
    let D := restMassActualOriginalLapseJacobiDivergence A N Q C hDim
    let V := fun n x=>(N x)^2*restMassActualAtlasCotangentNormSq A (η n) x
    let W := fun n x=>(N x)^2*restMassActualAtlasCotangentNormSq A (χ n) x
    (∀ n,Integrable (V n) A.volume)→(∀ n,Integrable (W n) A.volume)→
    (∀ n,Integrable (D.pairing (χ n)) A.volume)→
    Tendsto (fun n=>∫ x,V n x ∂A.volume) atTop (𝓝 0)→
    Tendsto (fun n=>∫ x,W n x ∂A.volume) atTop (𝓝 0)→
    Tendsto (fun n=>∫ x,D.pairing (χ n) x ∂A.volume) atTop (𝓝 0) := by
  intro D V W VI WI QI Vr Wr
  apply rest_mass_inner_caccioppoli_zero_pairing_limit _ _ _ Vr Wr
  intro n
  let u := fun x=>η n x*η n x
  have us : restActualSpatialWrittenSmooth A u := fun p=>(ηs n p).mul (ηs n p)
  have uc : HasCompactSupport u := ηK n
  have H := D.native_global_compact_separate_pairings compatible u us uc
  have EI : Integrable (fun x=>(η n x)^2*D.divergence x) A.volume := by
    simpa only [u,pow_two] using H.1
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have PI : Integrable (D.pairing u) A.volume :=
    (D.pairing_continuous u us).integrable_of_hasCompactSupport
      (D.pairing_has_compact_support_of_actual_cutoff u uc)
  exact rest_mass_actual_inner_flux_controlled_without_normal_derivative_trace A N Q C hDim
    compatible (η n) (χ n) (ηs n) (ηK n) (matchCut n) EI PI (VI n) (QI n) (WI n)

#print axioms RestActualSpatialDivergenceField.pairing_has_compact_support_of_actual_cutoff
#print axioms rest_mass_actual_inner_end_pairing_vanishes_from_true_cutoff_prices
end
end EMClassification.Tod3.RestHarmonic
